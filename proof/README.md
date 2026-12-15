# Checking the proof

[BinaryStretch.lean](BinaryStretch.lean) is the entire local mathematical development. It imports external libraries at the revisions in [lake-manifest.json](lake-manifest.json). The file is identical to the source used to typeset the appendix.

## Reproduce the checks

Use Linux or WSL, Git, Python 3.10 or newer, and the Lean distribution specified by [lean-toolchain](lean-toolchain). An elan installation can select that distribution. For the full comparison, include the distribution's additional proof checkers and install a working `bwrap` (bubblewrap). Use a normal project directory with a real `.lake` directory. The first run needs the upstream packages and may take considerable time and disk space.

From the repository root, run

```sh
sha256sum -c SHA256SUMS
cd proof
python3 -B verify.py --output replay
```

The default run builds the solution, checks its dependencies and performs both comparisons. Successful comparisons end with `Your solution is okay!`. The [recorded run](verification/replay.txt) includes all output from the verifier. Build times and cached job counts may differ.

- `lake build BinaryStretch` builds the proof alone.
- `python3 -B verify.py --audit-only --output replay` also checks the axioms, dependencies and reachability of local declarations.
- `python3 -B verify.py --comparison original` and `python3 -B verify.py --comparison standalone` select one comparison at a time.

Run a single verification process per working tree. The comparator uses a temporary `.references` directory and removes it on exit.

## What is checked

The original [bit-level test](tests/Target.lean.fixed) uses only Lean's prelude. [The second test](tests/PaperTest.lean.fixed) uses PaperLib. Their text and the [four theorem statements](tests/Generator.claims) are kept separately from the solution and checked against their recorded hashes. These are the author's formalizations of the question. The [original paper, §1.2](https://www.cs.columbia.edu/~atw12/papers/linearlength14.pdf#page=4), states the question in prose.

| Statement | Meaning |
| --- | --- |
| [`Standard.at_length`](BinaryStretch.lean#L1122) | The finite estimate at a block length that meets the stated inequalities. |
| [`Standard.paper_stretch`](BinaryStretch.lean#L1134) | The all-length result for decision branching programs in PaperLib. |
| [`Standard.equivalence`](BinaryStretch.lean#L1171) | Equivalence between the two formulations. |
| [`Extension.binary_stretch`](BinaryStretch.lean#L1176) | The binary stretch theorem in the original test. |

The first comparison elaborates the solution against the separately supplied definitions with their original imports. The second checks the published file directly against the same statements elaborated with its module header. Each comparison runs `lake comparator --paranoid`. The log reports the Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default kernel checks.

The log includes `sorry` warnings from the temporary reference module. Its only purpose is to supply the expected statement types to the comparator. The solution never imports it. The log also shows module-system warnings when the original imports are used. [BinaryStretch.lean](BinaryStretch.lean) contains no proof placeholders.

[The axiom audit](verification/audit.json) reports only `propext`, `Classical.choice` and `Quot.sound` for each theorem. The [PaperLib inventory](verification/paperlib.tsv) counts 43 distinct directly referenced declarations across eight modules. The count includes definitions and constructors. The [full library inventory](verification/library.tsv) lists direct references to all the libraries. Traversal follows local declarations and stops at each library boundary.

Equation (1) is the normalized form of the integer inequality. The denominator is $2^{m+b}$. The passage to a requested output length and the extension to independent random coins are mathematical deductions in the paper. The kernel checks cover the four statements listed above.

The [source digest](verification/source.sha256) and the repository checksums identify this version. Retain a trusted copy of the checksums separately when comparing revisions.
