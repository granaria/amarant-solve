#!/usr/bin/env python3
"""Copies the list of problems from Amarant into problems/. Standard library only.

problems/<problem>.json   what the check needs to know: the verification contract and whether the problem is open
problems/<problem>.lean   the pinned statement, for a Lean problem whose target declares `theorem solution` in namespace Amarant

A pinned statement is the problem's Lean target as Amarant publishes it, unchanged. The check compiles it as the module
AmarantProblem; a proof imports it and must state exactly the type of Amarant.solution.
"""
import json
import os
import re
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9._-]{1,79}$")
CONTRACTS = {"lean4_proof", "certified_computation", "reproducible_computation", "reviewed_argument", "paper_preprint"}


def get(url):
    request = urllib.request.Request(url, headers={"User-Agent": "solve-check/1", "Accept": "application/json"})
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.loads(response.read(20_000_000).decode("utf-8"))


def strip_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def main():
    with open(os.path.join(ROOT, "tools", "config.json"), encoding="utf-8") as handle:
        site = json.load(handle)["site"].rstrip("/")
    problems, offset = [], 0
    while True:
        page = get(f"{site}/api/solve/problems?status=all&limit=100&offset={offset}")
        problems += page["problems"]
        offset += len(page["problems"])
        if not page["problems"] or offset >= int(page.get("total", 0)):
            break
    out = os.path.join(ROOT, "problems")
    os.makedirs(out, exist_ok=True)
    written = 0
    for p in problems:
        slug = p.get("slug", "")
        if not SLUG_RE.match(slug) or p.get("contract") not in CONTRACTS:
            print("skipped:", repr(slug)[:90], file=sys.stderr)
            continue
        target = p.get("leanSkeleton") or ""
        code = strip_comments(target)
        pinned = p["contract"] == "lean4_proof" and bool(re.search(r"\bnamespace\s+Amarant\b", code)) and bool(re.search(r"\btheorem\s+solution\b", code))
        record = {"slug": slug, "title": p.get("title", ""), "contract": p["contract"], "status": p.get("status", ""), "kind": p.get("kind", ""),
                  "field": p.get("field", ""), "level": p.get("level", ""), "url": f"{site}/solve/p/{slug}", "pinnedStatement": pinned}
        with open(os.path.join(out, slug + ".json"), "w", encoding="utf-8") as handle:
            json.dump(record, handle, indent=1, ensure_ascii=False)
            handle.write("\n")
        lean = os.path.join(out, slug + ".lean")
        if pinned:
            with open(lean, "w", encoding="utf-8") as handle:
                handle.write(target.rstrip("\n") + "\n")
        elif os.path.exists(lean):
            os.remove(lean)
        written += 1
    print(f"{written} problems written from {site}")


if __name__ == "__main__":
    main()
