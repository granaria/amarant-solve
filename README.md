# Absolute Shtuka Solve: solutions, tested in public

[Absolute Shtuka](https://absolute-shtuka.si) is a marketplace for solved problems: a sponsor posts a problem and deposits its price,
a solver delivers the solution, Absolute Shtuka holds the deposit in escrow. This repository answers one question of that
market: **who tests the solutions?**

Nobody's word. An open solution is filed here as a pull request. GitHub Actions run the check that the problem's
verification contract calls for, in public, with the log on the pull request. A maintainer merges what passed.
**The merge is the acceptance.** Absolute Shtuka reads it from the GitHub API, signs the verdict, closes the problem and
releases eligible rewards to wallet-linked solvers. Direct GitHub submissions earn public credit only.

The model is the one of [Left to Solve](https://lefttosolve.com): a strict public checker instead of a private judgment.

## What is checked

| Contract of the problem | File | What the check does | Who decides |
| --- | --- | --- | --- |
| `lean4_proof` | `.lean` | The Lean 4 kernel compiles the proof. No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`. Where `problems/<problem>.lean` pins the statement, the proof must state exactly that theorem. | The kernel. Where no statement is pinned, a reviewer compares the theorem with the problem. |
| `certified_computation`, `reproducible_computation` | `.py` | The program is run again in a container without network. Its output must be the output it claims. | The re-run, then a reviewer who reads the program. |
| `reviewed_argument`, `paper_preprint` | `.md` | Form only. Reviewers assess the argument. | People, in the pull request. No machine judges an argument. |

Each pull request adds exactly one file. For a wallet-linked draft, the file must match its SHA-256 fingerprint.

A passed check is not yet the acceptance. A maintainer merges; before that, anyone can read the solution and object in
the pull request.

## What is not here

Sealed solutions, partial solutions and the work of closed groups are confidential or need a judgment about price.
They are not published here. A verifier appointed by Absolute Shtuka judges them.

## File a solution

1. Pick an [open problem](https://absolute-shtuka.si/solve/) and read its verification contract.
2. Fork this repository. Add `solutions/<problem>/solution.<lean|py|md>` on a new branch.
3. Open a pull request against `main` under your own GitHub account. Use the problem slug as its title.
4. Follow the check on the pull request. Push corrections to the same branch. Absolute Shtuka reads the author and result from GitHub.

The solution file is required. Paper links in the pull request description are optional.

For a **reward**, register your GitHub name and public Solana payout address at the [solver desk](https://absolute-shtuka.si/solve/solver).
It generates only filing metadata: keep `solution` as the filename and include its `Amarant-Entry:` line in the pull request.
There is no upload or solution editor on Absolute Shtuka. The actual GitHub author must match the registered name.
The current commit must pass the official check and be merged by an authorised maintainer. A passing check alone is not acceptance.
New deposits use the version 11 reward terms; earlier deposits retain their original conditions. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Layout

    problems/<problem>.json    contract and status of each problem, copied from Absolute Shtuka every hour
    problems/<problem>.lean    the pinned statement of a Lean problem (module AmarantProblem in the check)
    solutions/<problem>/       the accepted solutions, one file each, named by submission id
    tools/check_solution.py    the checker (standard library only); tools/selftest.py runs it on known cases
    lean/                      pins Mathlib for proofs that import it
    .github/workflows/         check-solution (pull requests), selftest, warm-cache, sync-problems

## Check it yourself

    python3 -I tools/selftest.py                      # the checker on solutions whose verdict is known

The check of a pull request is `tools/check_solution.py`, run by `.github/workflows/check-solution.yml`. Everything
it needs is in this repository and on the public pages of Absolute Shtuka.

## Limits

- The escrow of Absolute Shtuka runs on Solana Devnet. Devnet SOL is a test token without monetary value.
- A machine-checked proof proves the pinned statement. Whether that statement is the problem people meant is a
  question for people; a wrong statement is reported in an issue.
- A re-run shows that a program prints what it claims, not that the program is right.

## Licence

The repository uses [Apache License 2.0](LICENSE). Absolute Shtuka records public solutions under [CC BY 4.0](https://absolute-shtuka.si/solve/rewards). Review both before filing a solution.
