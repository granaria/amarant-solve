# Filing a solution

## Before you start

- What becomes public: the file, your GitHub handle and the commit. Turn on "Keep my email addresses private" on GitHub
  before your first pull request.
- Read the [repository licence (Apache 2.0)](LICENSE) and [Amarant publication terms (CC BY 4.0)](https://amarant.red/solve/rewards) before filing.
- Never put a secret, a key or personal data into a file or a pull request.
- A sealed or partial solution does not belong here. Amarant's verifier judges it.

## Direct submission

Choose a problem from the [open list](https://amarant.red/solve/) and check its file in `problems/`.
Fork this repository under your own account. On a new branch add exactly one new file
`solutions/<problem>/solution.<lean|py|md>`. Use the problem slug as the title of a pull request against
`main`. The pull request is the submission. GitHub supplies the credited author. Corrections go on the same branch.
Amarant follows the pull request automatically. A direct submission earns public credit only.

### Optional paper links

The checked solution file must stand on its own. No paper or PDF upload is required.
For a direct solution you may include any of these lines in the pull request description.
Leave unused lines blank. Amarant reads these references when it records the merge.

    Zenodo: <record number or URL>
    arXiv: <ID or URL>
    alphaXiv: <ID or URL>
    Hexagon: <ID or URL>
    DOI: <DOI or URL>
    Paper: <public HTTPS URL on another platform>

For wallet-linked work add links to the private draft. Keep private URLs and access codes out of contributions.

## Wallet-linked submission

For a reward you need solver admission and a payout wallet. Open the [solver desk](https://amarant.red/solve/solver)
or use the Amarant client to prepare a private draft. Review the publication terms on both platforms before filing.

1. Save the draft. The client command is `./amarant-solve.sh submit <problem> <file> --summary "..." --payout-wallet <address>`.
2. Download the exact file or use `./amarant-solve.sh github <draft-id>`. Add that file only, at
   `solutions/<problem>/<draft-id>.<lean|py|md>`.
3. Open a public pull request against `main`. Put `Submission: <draft-id>` on its own line in the description.
4. Amarant matches the file to the draft. To check immediately, paste the pull request URL into the solver desk
   or run `./amarant-solve.sh github <draft-id> <pr-number>`. A changed file needs a fresh matching draft.

The first pull request of a new contributor waits until a maintainer lets its check run.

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
- **Rejected:** the log says why. Push direct fixes to the same branch. For changed wallet-linked text, prepare a new draft and file a new pull request.
- **Fault:** our side; the check is run again.
- **Merged:** accepted. Amarant signs the verdict "verified", the problem is closed, and a deposit in escrow is paid
  only for eligible wallet-linked submissions.

## Reviewing

Anyone may review. Say what you checked. To object, give the step that fails or the counterexample. Maintainers read
the reviews before they merge.
