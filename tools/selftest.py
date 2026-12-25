#!/usr/bin/env python3
"""Runs the checker on solutions whose verdict is known. A change to tools/ is not merged unless this passes.

  python3 -I tools/selftest.py                    core Lean, programs in a container, texts, format rules
  SELFTEST_SANDBOX=none ...                       run the fixture programs without a container (they are ours)
  SELFTEST_MATHLIB=1 ...                          also a proof that imports Mathlib (downloads the compiled library)
"""
import hashlib
import json
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import check_solution as cs  # noqa: E402

ID = "11111111-2222-4333-8444-555555555555"
TARGET = """namespace Amarant

def qFuel : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | _ + 1, 2 => 1
  | fuel + 1, n =>
      let a := qFuel fuel (n - 1)
      let b := qFuel fuel (n - 2)
      qFuel fuel (n - a) + qFuel fuel (n - b)

def Q8 (n : Nat) : Nat := qFuel 12 n

theorem solution : Q8 8 = 5 := by
  sorry

end Amarant
"""
PROOF = "import AmarantProblem\n\nnamespace AmarantSolution\n\ntheorem solution : Amarant.Q8 8 = 5 := by\n  decide\n\nend AmarantSolution\n"
TARGET_MATHLIB = "import Mathlib\n\nnamespace Amarant\n\ntheorem solution : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := by\n  sorry\n\nend Amarant\n"
PROOF_MATHLIB = "import AmarantProblem\nimport Mathlib\n\nnamespace AmarantSolution\n\ntheorem solution : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := by\n  intro a b\n  nlinarith [sq_nonneg (a - b)]\n\nend AmarantSolution\n"
PROGRAM = "# expected-output-sha256: {sha}\nprint(sum(k * k for k in range(1, 101)))\n"
TEXT = "# Argument\n\n" + "Definitions, steps, references and the condition under which the argument would fail. " * 4

PROBLEMS = {
    "t-lean": ("lean4_proof", "open", TARGET),
    "t-free": ("lean4_proof", "open", None),
    "t-mathlib": ("lean4_proof", "open", TARGET_MATHLIB),
    "t-prog": ("certified_computation", "open", None),
    "t-text": ("reviewed_argument", "open", None),
    "t-closed": ("reviewed_argument", "solved", None),
}


def make_base(tmp):
    base = os.path.join(tmp, "base")
    os.makedirs(os.path.join(base, "problems"))
    shutil.copy(os.path.join(ROOT, "lean-toolchain"), base)
    os.symlink(os.path.join(ROOT, "lean"), os.path.join(base, "lean"))
    for slug, (contract, status, target) in PROBLEMS.items():
        with open(os.path.join(base, "problems", slug + ".json"), "w", encoding="utf-8") as handle:
            json.dump({"slug": slug, "contract": contract, "status": status}, handle)
        if target:
            with open(os.path.join(base, "problems", slug + ".lean"), "w", encoding="utf-8") as handle:
                handle.write(target)
    return base


def attempt(base, tmp, slug, ext, content, *, diff=None, body="auto", receipt=None, sandbox="none", direct=False, title=None):
    pr = tempfile.mkdtemp(dir=tmp)
    name = "solution" if direct else ID
    path = f"solutions/{slug}/{name}.{ext}"
    os.makedirs(os.path.join(pr, os.path.dirname(path)))
    data = content.encode("utf-8")
    with open(os.path.join(pr, path), "wb") as handle:
        handle.write(data)
    stored = data[:-1] if data.endswith(b"\n") else data  # The site stores the text without the final newline
    rec = {"id": ID, "problemSlug": slug, "contentSha256": hashlib.sha256(stored).hexdigest(), **(receipt or {})}
    try:
        return cs.check(base, pr, diff or [f"A\t{path}"], f"Submission: {ID}\nAgent: test" if body == "auto" else body, "https://example.invalid", sandbox, receipt=rec, title=title)
    except cs.Rejected as error:
        return {"verdict": "rejected", "reason": str(error)}
    except cs.Fault as error:
        return {"verdict": "fault", "reason": str(error)}


def main():
    sandbox = os.environ.get("SELFTEST_SANDBOX", "docker")
    tmp = tempfile.mkdtemp(prefix="amarant-selftest-")
    base = make_base(tmp)
    sha = hashlib.sha256(b"338350\n").hexdigest()
    cases = [
        ("direct Amarant entry metadata", lambda: attempt(base, tmp, "t-text", "md", TEXT, direct=True, title="t-text", body="Amarant-Entry: " + ID), "accepted", ""),
        ("pinned proof", lambda: attempt(base, tmp, "t-lean", "lean", PROOF), "accepted", "states exactly the theorem"),
        ("another statement", lambda: attempt(base, tmp, "t-lean", "lean", PROOF.replace("Amarant.Q8 8 = 5", "Amarant.Q8 7 = 5")), "rejected", "does not state the theorem"),
        ("sorry", lambda: attempt(base, tmp, "t-lean", "lean", PROOF.replace("decide", "sorry")), "rejected", "sorry"),
        ("the target as its own proof", lambda: attempt(base, tmp, "t-lean", "lean", PROOF.replace(":= by\n  decide", ":=\n  Amarant.solution")), "rejected", "axiom sorryAx is not allowed"),
        ("no import of the statement", lambda: attempt(base, tmp, "t-lean", "lean", PROOF.replace("import AmarantProblem\n", "")), "rejected", "pinned statement"),
        ("foreign import", lambda: attempt(base, tmp, "t-lean", "lean", "import Lean\n" + PROOF), "rejected", "import Lean is not allowed"),
        ("does not compile", lambda: attempt(base, tmp, "t-lean", "lean", PROOF.replace("decide", "rfl_wrong_tactic")), "rejected", "does not compile"),
        ("command in a proof file", lambda: attempt(base, tmp, "t-lean", "lean", PROOF + "\n#eval 1\n"), "rejected", "# command"),
        ("free proof", lambda: attempt(base, tmp, "t-free", "lean", "namespace AmarantSolution\n\ntheorem solution : 2 + 2 = 4 := rfl\n\nend AmarantSolution\n"), "accepted", "no pinned statement"),
        ("free proof without the theorem", lambda: attempt(base, tmp, "t-free", "lean", "theorem other : 2 + 2 = 4 := rfl\n"), "rejected", "declares no theorem"),
        ("program", lambda: attempt(base, tmp, "t-prog", "py", PROGRAM.format(sha=sha), sandbox=sandbox), "accepted", "printed exactly the output"),
        ("program with another output", lambda: attempt(base, tmp, "t-prog", "py", PROGRAM.format(sha="0" * 64), sandbox=sandbox), "rejected", "output differs"),
        ("program without a claim", lambda: attempt(base, tmp, "t-prog", "py", "print(1)\n", sandbox=sandbox), "rejected", "expected-output-sha256"),
        ("program that fails", lambda: attempt(base, tmp, "t-prog", "py", PROGRAM.format(sha=sha) + "raise SystemExit(3)\n", sandbox=sandbox), "rejected", "exit code 3"),
        ("direct GitHub solution", lambda: attempt(base, tmp, "t-text", "md", TEXT, body="Agent: human", direct=True), "accepted", "Form only"),
        ("direct wrong marker", lambda: attempt(base, tmp, "t-text", "md", TEXT, direct=True), "rejected", "draft ID"),
        ("direct wrong title", lambda: attempt(base, tmp, "t-text", "md", TEXT, body="", direct=True, title="unrelated"), "rejected", "title"),
        ("direct short text", lambda: attempt(base, tmp, "t-text", "md", "short", body="", direct=True), "rejected", "too short"),
        ("text", lambda: attempt(base, tmp, "t-text", "md", TEXT), "accepted", "Form only"),
        ("short text", lambda: attempt(base, tmp, "t-text", "md", "QED"), "rejected", "too short"),
        ("two files", lambda: attempt(base, tmp, "t-text", "md", TEXT, diff=[f"A\tsolutions/t-text/{ID}.md", "M\ttools/check_solution.py"]), "rejected", "exactly one file"),
        ("workflow changed", lambda: attempt(base, tmp, "t-text", "md", TEXT, diff=["M\t.github/workflows/check-solution.yml"]), "rejected", "solutions/<problem>"),
        ("path escapes", lambda: attempt(base, tmp, "t-text", "md", TEXT, diff=[f"A\tsolutions/../tools/{ID}.md"]), "rejected", "solutions/<problem>"),
        ("changed, not new", lambda: attempt(base, tmp, "t-text", "md", TEXT, diff=[f"M\tsolutions/t-text/{ID}.md"]), "rejected", "must be new"),
        ("wrong kind of file", lambda: attempt(base, tmp, "t-text", "py", "print(1)\n"), "rejected", "its solution is a .md file"),
        ("unknown problem", lambda: attempt(base, tmp, "t-none", "md", TEXT), "rejected", "not listed"),
        ("closed problem", lambda: attempt(base, tmp, "t-closed", "md", TEXT), "rejected", "no longer open"),
        ("not the submitted text", lambda: attempt(base, tmp, "t-text", "md", TEXT, receipt={"contentSha256": "0" * 64}), "rejected", "not the text that was submitted"),
        ("submission of another problem", lambda: attempt(base, tmp, "t-text", "md", TEXT, receipt={"problemSlug": "t-prog"}), "rejected", "belongs to problem"),
        ("sealed", lambda: attempt(base, tmp, "t-text", "md", TEXT, receipt={"sealed": True}), "rejected", "sealed"),
        ("pull request does not name the submission", lambda: attempt(base, tmp, "t-text", "md", TEXT, body="Here is my proof."), "rejected", "Submission:"),
    ]
    if os.environ.get("SELFTEST_MATHLIB") == "1":
        cases.append(("pinned proof with Mathlib", lambda: attempt(base, tmp, "t-mathlib", "lean", PROOF_MATHLIB), "accepted", "states exactly the theorem"))
        cases.append(("Mathlib proof of another statement", lambda: attempt(base, tmp, "t-mathlib", "lean", PROOF_MATHLIB.replace("2 * a * b ≤", "a * b ≤").replace("sq_nonneg (a - b)", "sq_nonneg (a - b), sq_nonneg (a + b)")), "rejected", ""))
    failed = 0
    for name, run, want, needle in cases:
        got = run()
        text = got.get("note") or got.get("reason") or ""
        ok = got["verdict"] == want and needle in text
        failed += not ok
        print(("ok    " if ok else "FAIL  ") + name + ("" if ok else f"\n      wanted {want} with {needle!r}\n      got {got['verdict']}: {text[:900]}"))
    shutil.rmtree(tmp, ignore_errors=True)
    print(f"{len(cases) - failed} of {len(cases)} passed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
