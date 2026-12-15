#!/usr/bin/env python3
"""Checks one solution filed as a pull request. Standard library only.

This script always comes from main, never from the pull request. Everything it reads from the pull request is data: file
names are matched against a strict pattern before they are used, a Lean file is linted before anything compiles, and a
program runs only inside a container without network.

A direct solution is one new file, solutions/<problem>/solution.<ext>. Wallet-linked submissions use a private draft
ID instead of "solution" and must match its fingerprint (one final newline aside). What the check does
depends on the verification contract of the problem:

  lean4_proof                the Lean 4 kernel compiles the proof, its axioms are audited, and where problems/<problem>.lean
                             pins the statement, the proof must state exactly that theorem
  certified_computation,     the program is run again without network; its output must be the output it claims
  reproducible_computation
  reviewed_argument,         form only; people review the text in the pull request
  paper_preprint

Exit code 0: accepted by this check. 1: rejected (the reason is printed). 2: fault on our side, run it again.
A passed check is not the acceptance. A maintainer merges what passed; the merge is the acceptance.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request

EXT = {"lean4_proof": "lean", "certified_computation": "py", "reproducible_computation": "py", "reviewed_argument": "md", "paper_preprint": "md"}
PATH_RE = re.compile(r"^solutions/([a-z0-9][a-z0-9._-]{1,79})/(solution|[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12})\.(lean|py|md)$")
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MAX_BYTES = 800_000
LEAN_TIMEOUT = 30 * 60
RUN_TIMEOUT = 20 * 60
MAX_OUTPUT = 4 * 1024 * 1024
PYTHON_IMAGE = "python:3.12-slim"

LEAN_FORBIDDEN = [
    ("sorry", r"\bsorry\b"), ("admit", r"\badmit\b"), ("axiom", r"\baxiom\b"), ("native_decide", r"\bnative_decide\b"),
    ("decide := true", r"\bdecide\s*:=\s*true\b"), ("unsafe", r"\bunsafe\b"), ("partial", r"\bpartial\b"),
    ("implemented_by", r"\bimplemented_by\b"), ("extern", r"\bextern\b"), ("macro", r"\bmacro(?:_rules)?\b"),
    ("syntax", r"\bsyntax\b"), ("elab", r"\belab(?:_rules)?\b"), ("notation", r"\b(?:notation|infix[lr]?|prefix|postfix)\b"),
    ("initialize", r"\b(?:builtin_)?initialize\b"), ("run_cmd/run_tac", r"\brun_(?:cmd|tac|meta|elab)\b"), ("simproc", r"\bsimproc\b"),
    ("sorryAx", r"\bsorryAx\b"), ("opaque", r"\bopaque\b"), ("attribute", r"\battribute\b"),
    ("IO or elaborator monads", r"\b(?:IO|BaseIO|EIO|CoreM|MetaM|TacticM|TermElabM|CommandElabM|MonadLog|MessageData)\b"),
    ("Elab namespace", r"\bElab\."), ("dbgTrace/reduceBool/reduceNat", r"\b(?:dbgTrace|dbg_trace|reduceBool|reduceNat)\b"),
    ("# command", r"^\s*#[A-Za-z_]|(?:^|\s)#(?:eval|check|print|reduce|synth|exit|guard|guard_msgs|help|find|lint|html|widget|check_failure|simp|norm_num|where)\b"), ("set_option", r"\bset_option\s+(?!maxHeartbeats\b|maxRecDepth\b|synthInstance\.maxHeartbeats\b|synthInstance\.maxSize\b)"),
    ("double quote", r"\""),
]


class Rejected(Exception):
    pass


class Fault(Exception):
    pass


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        two = src[i:i + 2]
        if depth == 0 and two == "--":
            while i < len(src) and src[i] != "\n":
                i += 1
            continue
        if two == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and two == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def validate_change(diff_lines):
    """diff_lines: the output of `git diff --name-status --no-renames base merge`. Returns (path, problem, submission, ext)."""
    lines = [line for line in diff_lines if line.strip()]
    if len(lines) != 1:
        raise Rejected(f"a pull request adds exactly one file under solutions/ and changes nothing else; this one changes {len(lines)} files")
    parts = lines[0].split("\t")
    if len(parts) != 2:
        raise Rejected("a pull request adds exactly one file under solutions/")
    status, path = parts
    match = PATH_RE.match(path)
    if not match:
        raise Rejected("the file must be solutions/<problem>/solution.<lean|py|md> or use the ID of an Amarant draft in place of solution")
    if status != "A":
        raise Rejected("the file must be new; a solution that is already here is not changed, a better one is a new submission")
    return path, match.group(1), match.group(2), match.group(3)


def load_problem(base, slug):
    path = os.path.join(base, "problems", slug + ".json")
    if not os.path.isfile(path):
        raise Rejected(f"problem {slug} is not listed in problems/ yet; the list is refreshed from Amarant every hour")
    with open(path, encoding="utf-8") as handle:
        problem = json.load(handle)
    if problem.get("slug") != slug or problem.get("contract") not in EXT:
        raise Fault(f"problems/{slug}.json is not a valid problem record")
    return problem


def fetch_receipt(site, submission):
    url = f"{site}/solve/submissions/{submission}/receipt.json"
    last = None
    for _ in range(3):
        try:
            request = urllib.request.Request(url, headers={"User-Agent": "solve-check/1", "Accept": "application/json"})
            with urllib.request.urlopen(request, timeout=20) as response:
                return json.loads(response.read(2_000_000).decode("utf-8"))
        except urllib.error.HTTPError as error:
            if error.code == 404:
                raise Rejected(f"Amarant has no submission {submission}; prepare a draft or use the direct filename solution")
            last = error
        except Exception as error:  # network trouble is our side, not the solver's
            last = error
    raise Fault(f"the receipt could not be read from {url}: {last}")


def check_receipt(receipt, data, slug, body):
    if receipt.get("problemSlug") != slug:
        raise Rejected(f"submission {receipt.get('id')} belongs to problem {receipt.get('problemSlug')}, not to {slug}")
    if receipt.get("sealed"):
        raise Rejected("a sealed solution is not published here; an Amarant verifier judges it")
    want = receipt.get("contentSha256")
    stripped = data[:-1] if data.endswith(b"\n") else data
    if want not in (sha256(data), sha256(stripped)):
        raise Rejected("the file is not the text that was submitted to Amarant (SHA-256 differs); submit the changed text there first, then file that")
    if body is not None and not re.search(r"^[ \t]*Submission:[ \t]*" + re.escape(receipt.get("id", "")) + r"[ \t]*\r?$", body, re.I | re.M):
        raise Rejected(f"the pull request text must contain the line: Submission: {receipt.get('id')}")


# ---- Lean ----------------------------------------------------------------------------------------------------------------

def lean_lint(text, pinned):
    stripped = strip_lean_comments(text)
    hits = [name for name, pattern in LEAN_FORBIDDEN if re.search(pattern, stripped, re.M)]
    if hits:
        raise Rejected("not allowed in a proof file: " + ", ".join(hits))
    imports = re.findall(r"^\s*import\s+(\S+)\s*$", stripped, re.M)
    for name in imports:
        if name != "AmarantProblem" and not re.fullmatch(r"Mathlib(\.[A-Za-z0-9_]+)*", name):
            raise Rejected(f"import {name} is not allowed; a proof imports AmarantProblem (the pinned statement) and Mathlib modules only")
    if pinned and "AmarantProblem" not in imports:
        raise Rejected("this problem has a pinned statement: the file must begin with `import AmarantProblem` and prove `theorem AmarantSolution.solution` with exactly that statement")
    if not pinned and "AmarantProblem" in imports:
        raise Rejected("this problem has no pinned statement in problems/, so there is no AmarantProblem to import")
    return any(name.startswith("Mathlib") for name in imports)


AUDIT_PINNED = """import Lean
import AmarantProblem
import AmarantSolution
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let some target := env.find? `Amarant.solution | throwError "AUDIT FAIL: the pinned statement declares no theorem Amarant.solution"
  let some proof := env.find? `AmarantSolution.solution | throwError "AUDIT FAIL: the file declares no theorem AmarantSolution.solution"
  unless proof matches .thmInfo _ do throwError "AUDIT FAIL: AmarantSolution.solution is not a theorem"
  unless proof.type == target.type && proof.levelParams == target.levelParams do
    throwError "AUDIT FAIL: AmarantSolution.solution does not state the theorem of the problem"
  let axioms ← collectAxioms `AmarantSolution.solution
  for a in axioms do
    unless [ALLOWED].contains a do throwError "AUDIT FAIL: axiom {a} is not allowed"
  logInfo m!"AUDIT OK pinned"
"""

AUDIT_FREE = """import Lean
import AmarantSolution
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let name ← match env.find? `AmarantSolution.solution, env.find? `Amarant.solution with
    | some _, _ => pure `AmarantSolution.solution
    | none, some _ => pure `Amarant.solution
    | none, none => throwError "AUDIT FAIL: the file declares no theorem AmarantSolution.solution"
  let some proof := env.find? name | throwError "AUDIT FAIL: no theorem"
  unless proof matches .thmInfo _ do throwError "AUDIT FAIL: {name} is not a theorem"
  let axioms ← collectAxioms name
  for a in axioms do
    unless [ALLOWED].contains a do throwError "AUDIT FAIL: axiom {a} is not allowed"
  logInfo m!"AUDIT OK free"
"""


def run(cmd, cwd, env, timeout, what):
    try:
        done = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, f"{what}: stopped after {timeout // 60} minutes"
    except FileNotFoundError:
        raise Fault(f"{cmd[0]} is not installed on the checker")
    return done.returncode, done.stdout.decode("utf-8", "replace")[-6000:]


def check_lean(base, data, problem, work):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise Rejected("the file is not UTF-8 text")
    target_file = os.path.join(base, "problems", problem["slug"] + ".lean")
    pinned = os.path.isfile(target_file)
    needs_mathlib = lean_lint(text, pinned)
    env = dict(os.environ)
    toolchain = os.environ.get("AMARANT_LEAN_TOOLCHAIN") or open(os.path.join(base, "lean-toolchain"), encoding="utf-8").read().strip()
    env["ELAN_TOOLCHAIN"] = toolchain
    build = os.path.join(work, "build")
    os.makedirs(build)
    lean_path = [build]
    if pinned:
        with open(target_file, encoding="utf-8") as handle:
            target_text = handle.read()
        needs_mathlib = needs_mathlib or bool(re.search(r"^\s*import\s+Mathlib", strip_lean_comments(target_text), re.M))
    if needs_mathlib:
        project = os.path.join(base, "lean")
        if not os.path.isfile(os.path.join(project, "lake-manifest.json")):
            code, out = run(["lake", "update"], project, env, 25 * 60, "lake update")
            if code != 0:
                raise Fault("Mathlib could not be fetched on the checker:\n" + str(out))
        code, out = run(["lake", "exe", "cache", "get"], project, env, 25 * 60, "Mathlib cache")
        if code != 0:
            raise Fault("Mathlib could not be prepared on the checker:\n" + str(out))
        code, out = run(["lake", "env", "printenv", "LEAN_PATH"], project, env, 300, "lake env")
        if code != 0:
            raise Fault("the Lean search path could not be read:\n" + str(out))
        lean_path += [p for p in out.strip().splitlines()[-1].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(lean_path)

    def compile_module(name, source, timeout, ours):
        path = os.path.join(work, name + ".lean")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(source)
        code, out = run(["lean", "-o", os.path.join(build, name + ".olean"), path], work, env, timeout, name)
        if code != 0:
            message = f"{name} does not compile:\n{out}"
            raise Fault(message) if ours else Rejected(message)

    if pinned:
        compile_module("AmarantProblem", target_text, 20 * 60, True)
    compile_module("AmarantSolution", text, LEAN_TIMEOUT, False)
    audit = (AUDIT_PINNED if pinned else AUDIT_FREE).replace("ALLOWED", ", ".join("`" + a for a in ALLOWED_AXIOMS))
    path = os.path.join(work, "AmarantAudit.lean")
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(audit)
    code, out = run(["lean", path], work, env, 10 * 60, "audit")
    if code != 0 or "AUDIT OK" not in str(out):
        found = re.search(r"AUDIT FAIL: (.+)", str(out))
        if found:
            raise Rejected(found.group(1).strip())
        raise Fault("the audit did not finish:\n" + str(out))
    if pinned:
        return {"pinned": True, "note": f"The Lean 4 kernel ({toolchain}) accepted the proof. It states exactly the theorem pinned in problems/{problem['slug']}.lean and uses no axiom beyond {', '.join(ALLOWED_AXIOMS)}."}
    return {"pinned": False, "note": f"The Lean 4 kernel ({toolchain}) accepted the file and its theorem uses no axiom beyond {', '.join(ALLOWED_AXIOMS)}. This problem has no pinned statement: a reviewer compares the theorem with the problem before the merge."}


# ---- Programs ------------------------------------------------------------------------------------------------------------

def check_program(data, path, sandbox):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise Rejected("the file is not UTF-8 text")
    claims = re.findall(r"^#\s*expected-output-sha256:\s*([0-9a-f]{64})\s*$", text, re.M)
    if len(claims) != 1:
        raise Rejected("the program must carry exactly one comment line `# expected-output-sha256: <SHA-256 of everything it prints>`")
    if sandbox == "docker":
        cmd = ["docker", "run", "--rm", "--network", "none", "--memory", "4g", "--memory-swap", "4g", "--cpus", "2", "--pids-limit", "256",
               "--read-only", "--tmpfs", "/tmp:rw,size=512m", "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--user", "65534:65534",
               "-v", f"{os.path.abspath(path)}:/work/solution.py:ro", "-w", "/tmp", PYTHON_IMAGE, "python3", "-I", "/work/solution.py"]
    elif sandbox == "none":  # only for the self-test of this repository, on its own fixtures
        cmd = [sys.executable, "-I", os.path.abspath(path)]
    else:
        raise Fault(f"unknown sandbox {sandbox}")
    try:
        done = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=RUN_TIMEOUT, cwd=tempfile.gettempdir())
    except subprocess.TimeoutExpired:
        raise Rejected(f"the program did not finish within {RUN_TIMEOUT // 60} minutes")
    except FileNotFoundError:
        raise Fault(f"{cmd[0]} is not installed on the checker")
    if done.returncode == 125 and sandbox == "docker":
        raise Fault("the container could not be started:\n" + done.stderr.decode("utf-8", "replace")[-2000:])
    if done.returncode != 0:
        raise Rejected(f"the program ended with exit code {done.returncode}:\n" + done.stderr.decode("utf-8", "replace")[-3000:])
    if len(done.stdout) > MAX_OUTPUT:
        raise Rejected("the program prints more than 4 MB; print the result, not the working")
    got = sha256(done.stdout)
    if got != claims[0]:
        raise Rejected(f"the output differs from the claim: SHA-256 of the output here is {got}, the file claims {claims[0]}")
    return {"pinned": False, "note": "The program was run again without network access (Python 3.12, standard library only) and printed exactly the output it claims. A reviewer reads the program and decides whether that output settles the problem."}


def check_text(data):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise Rejected("the file is not UTF-8 text")
    if len(text.strip()) < 200:
        raise Rejected("the text is too short to be reviewed (under 200 characters)")
    return {"pinned": False, "note": "Form only: the file is the submitted text. No machine judges an argument or a paper. Reviewers read it in this pull request; a maintainer merges it if it solves the problem."}


def check(base, pr_dir, diff_lines, body, site, sandbox, receipt=None, title=None):
    path, slug, submission, ext = validate_change(diff_lines)
    problem = load_problem(base, slug)
    if EXT[problem["contract"]] != ext:
        raise Rejected(f"problem {slug} has the contract {problem['contract']}: its solution is a .{EXT[problem['contract']]} file")
    if problem.get("status") != "open":
        raise Rejected(f"problem {slug} is no longer open ({problem.get('status')})")
    full = os.path.join(pr_dir, path)
    if os.path.islink(full) or not os.path.isfile(full):
        raise Rejected("the file must be a regular file")
    with open(full, "rb") as handle:
        data = handle.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise Rejected("the file is larger than 800 kB")
    if submission == "solution":
        if title is not None and title.strip() != slug:
            raise Rejected(f"set the pull request title to {slug}")
        if re.search(r"^\s*Submission:", body or "", re.I | re.M):
            raise Rejected("a wallet-linked submission must use its draft ID as the filename")
    else:
        check_receipt(receipt if receipt is not None else fetch_receipt(site, submission), data, slug, body)
    work = tempfile.mkdtemp(prefix="amarant-check-")
    try:
        if ext == "lean":
            result = check_lean(base, data, problem, work)
        elif ext == "py":
            result = check_program(data, full, sandbox)
        else:
            result = check_text(data)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    return {"verdict": "accepted", "problem": slug, "submission": submission, "contract": problem["contract"], "path": path, **result}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", required=True, help="checkout of main: tools, problems, lean")
    parser.add_argument("--pr", required=True, help="checkout of the pull request's merge commit")
    parser.add_argument("--body-file", help="file with the pull request text")
    parser.add_argument("--sandbox", default="docker", choices=["docker", "none"])
    parser.add_argument("--out", default="verdict.json")
    args = parser.parse_args()
    with open(os.path.join(args.base, "tools", "config.json"), encoding="utf-8") as handle:
        site = json.load(handle)["site"].rstrip("/")
    body = open(args.body_file, encoding="utf-8", errors="replace").read() if args.body_file else None
    try:
        diff = subprocess.run(["git", "-C", args.pr, "diff", "--name-status", "--no-renames", "HEAD^1", "HEAD"], stdout=subprocess.PIPE, check=True).stdout.decode("utf-8", "replace").splitlines()
        verdict = check(args.base, args.pr, diff, body, site, args.sandbox, title=os.environ.get("PR_TITLE"))
        code = 0
    except Rejected as error:
        verdict, code = {"verdict": "rejected", "reason": str(error)}, 1
    except Fault as error:
        verdict, code = {"verdict": "fault", "reason": str(error)}, 2
    except Exception as error:  # a bug here must never read as a rejection of the solution
        verdict, code = {"verdict": "fault", "reason": f"{type(error).__name__}: {error}"}, 2
    with open(args.out, "w", encoding="utf-8") as handle:
        json.dump(verdict, handle, indent=1)
    title = {"accepted": "Check passed", "rejected": "Rejected", "fault": "Fault on the checker's side (run it again)"}[verdict["verdict"]]
    text = f"### {title}\n\n" + (verdict.get("note") or "```\n" + verdict.get("reason", "") + "\n```") + "\n"
    if verdict["verdict"] == "accepted":
        text += f"\nProblem `{verdict['problem']}` · submission `{verdict['submission']}` · contract `{verdict['contract']}`\n\nA passed check is not yet the acceptance. A maintainer merges the pull request; the merge is the acceptance, and Amarant then signs the verdict.\n"
    print(text)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as handle:
            handle.write(text)
    sys.exit(code)


if __name__ == "__main__":
    main()
