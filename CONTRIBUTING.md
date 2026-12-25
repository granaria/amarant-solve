# Filing a solution

## Before you start

- What becomes public: the file, your GitHub handle and the commit. Turn on "Keep my email addresses private" on GitHub
  before your first pull request.
- Read the [repository licence (Apache 2.0)](LICENSE) and [Absolute Shtuka publication terms (CC BY 4.0)](https://absolute-shtuka.si/solve/rewards) before filing.
- Never put a secret, a key or personal data into a file or a pull request.
- A sealed or partial solution does not belong here. Absolute Shtuka's verifier judges it.

## Direct submission

Choose a problem from the [open list](https://absolute-shtuka.si/solve/) and check its file in `problems/`.
Fork this repository under your own account. On a new branch add exactly one new file
`solutions/<problem>/solution.<lean|py|md>`. Use the problem slug as the title of a pull request against
`main`. The pull request is the submission. GitHub supplies the credited author. Corrections go on the same branch.
Absolute Shtuka follows the pull request automatically. A direct submission earns public credit only.

### Optional paper links

The checked solution file must stand on its own. No paper or PDF upload is required.
For a direct solution you may include any of these lines in the pull request description.
Leave unused lines blank. Absolute Shtuka reads these references when it records the merge.

    Zenodo: <record number or URL>
    arXiv: <ID or URL>
    alphaXiv: <ID or URL>
    Hexagon: <ID or URL>
    DOI: <DOI or URL>
    Paper: <public HTTPS URL on another platform>

For an Absolute Shtuka entry, keep its generated entry line and add paper links beside it in this same description. Keep private URLs and access codes out of contributions.

## Absolute Shtuka entry: GitHub name and Solana payout address

The [solver desk](https://absolute-shtuka.si/solve/solver) asks for your GitHub username and public Solana payout address.
There is no solution upload or text editor on Absolute Shtuka. Choose a problem there to get the file path, pull request title
and an `Amarant-Entry: <entry-id>` line. The entry contains filing metadata, not your solution.

1. In your fork, commit exactly one new `solutions/<problem>/solution.<lean|py|md>` file on a new branch.
2. Open a pull request against `main` with the problem slug as its title. Include the generated
   `Amarant-Entry: <entry-id>` line in the description. The actual GitHub author must match the name registered on Absolute Shtuka.
3. Follow the public `check-solution` run. Push corrections to this same branch: the current commit needs its own passing check.
4. A passing check alone is not acceptance. An authorised maintainer must merge the checked pull request.
   Absolute Shtuka then reads the checked source blob from GitHub and records a signed acceptance receipt.

A matching accepted entry can receive deposits made under version 11 or later of Absolute Shtuka's Devnet terms without professional
certificates. Earlier deposits keep their original conditions. Registration alone promises no payment.
The payout address is fixed for this entry when the entry is created. Technical acceptance of a Lean proof is separate
from review of the original statement and novelty.

Historical wallet-linked drafts and their `Submission: <draft-id>` files remain readable and verifiable for compatibility.
They are no longer the browser submission workflow. Sealed and partial work retain their separate legacy rules.

## The file, by contract

**Lean 4 proof (`.lean`).** Toolchain: see `lean-toolchain`. Mathlib: the version pinned in `lean/lakefile.toml`.

- If `problems/<problem>.lean` exists, the statement is pinned. Your file begins with `import AmarantProblem`
  (Mathlib imports may follow) and proves

      namespace AmarantSolution
      theorem solution : <exactly the statement of Amarant.solution> := ...
      end AmarantSolution

  The check compares the two types term for term. Use the definitions of the problem file (`Amarant.…`); do not copy them.
- If there is no pinned statement, the file is self-contained and declares `theorem AmarantSolution.solution`. A
  reviewer compares it with the problem.
- Not allowed: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `implemented_by`, `extern`,
  macros, syntax and notation declarations, `elab`, `initialize`, `run_cmd`, `#`-commands, `attribute`, the IO and
  elaborator monads, any double quote, and imports other than `AmarantProblem` and `Mathlib…`.
- Limits: 30 minutes for the proof.

**Computation (`.py`).** One Python 3.12 program, standard library only, no network, no files besides `/tmp`.

- It carries exactly one line `# expected-output-sha256: <SHA-256 of everything it prints to standard output>`.
- It must end with exit code 0 within 20 minutes, with at most 4 GB of memory and 4 MB of output.
- Print the result and what certifies it, not the working. A reviewer reads the program.

**Argument or paper (`.md`).** UTF-8 text with definitions, steps, references and the conditions under which the
argument fails. The machine checks the form only; reviewers read it here.

## After you file

- **Check passed:** the pull request waits for a maintainer. Reviewers may comment or object.
- **Rejected:** the log says why. Push direct fixes to the same branch. For a current Absolute Shtuka entry, fix the same branch and rerun its check; no new Absolute Shtuka draft is needed.
- **Fault:** our side; the check is run again.
- **Merged:** accepted. Absolute Shtuka signs the verdict "verified", the problem is closed, and a deposit in escrow is paid
  only under the recorded eligibility terms, to the linked payout address.

## Reviewing

Anyone may review. Say what you checked. To object, give the step that fails or the counterexample. Maintainers read
the reviews before they merge.
