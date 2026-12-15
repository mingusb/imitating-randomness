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
| [`Standard.at_length`](BinaryStretch.lean#L1123) | The finite estimate at a block length that meets the stated inequalities. |
| [`Standard.paper_stretch`](BinaryStretch.lean#L1135) | The all-length result for decision branching programs in PaperLib. |
| [`Standard.equivalence`](BinaryStretch.lean#L1172) | Equivalence between the two formulations. |
| [`Extension.binary_stretch`](BinaryStretch.lean#L1177) | The binary stretch theorem in the original test. |

The first comparison elaborates the solution against the separately supplied definitions with their original imports. The second checks the published file as written. Both comparisons use the original test imports for the reference statements. A local instance priority in the solution selects exactly the arithmetic operations that the bit-level test uses with Lean's prelude. Each comparison runs `lake comparator --paranoid`. The log reports the Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default kernel checks.

The log includes `sorry` warnings from the temporary reference module. Its only purpose is to supply the expected statement types to the comparator. The solution never imports it. The module-system warnings concern Mathlib imports in a file that keeps the original test's import style. [BinaryStretch.lean](BinaryStretch.lean) contains no proof placeholders.

[The axiom audit](verification/audit.json) reports only `propext`, `Classical.choice` and `Quot.sound` for each theorem. The [PaperLib inventory](verification/paperlib.tsv) counts 43 distinct directly referenced declarations across eight modules. The count includes definitions and constructors. The [full library inventory](verification/library.tsv) lists direct references to all the libraries. Traversal follows local declarations and stops at each library boundary.

Equation (1) is the normalized form of the integer inequality. The denominator is $2^{m+b}$. The slightly sharper error estimate in Section 5, the conversion to a requested output length, independent random coins and the applications in Sections 7–13 are mathematical deductions in the text. The kernel checks cover the four statements listed above.

The [source digest](verification/source.sha256) and the repository checksums identify this version. Retain a trusted copy of the checksums separately when comparing revisions.

## Reproduce the separate checks

The [additional run](verification/crosscheck.txt) uses module replay and direct export comparisons, following the checks described on [MIT's verification page](https://math.mit.edu/~drew/shortgrh/). This project uses Lean 4.36.0, the four statements above and one host. Both compilations use the same built dependencies. The con-ron and con-leche revisions below provide their own `--compare` commands.

After the default run from the `proof` directory, build these tools outside the repository. This example needs Git, elan, a C toolchain and Rust with Cargo. Run it in a shell that stops on errors.

```sh
tools=$(mktemp -d)
git clone --quiet https://github.com/digama0/lean4lean.git "$tools/lean4lean"
git -C "$tools/lean4lean" checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
(cd "$tools/lean4lean" && lake build lean4lean)

git clone --quiet https://github.com/leanprover/con-ron.git "$tools/con-ron"
git -C "$tools/con-ron" checkout --detach 3f22699b8fd370f97fa9a784f7df7c5decf8e100
(cd "$tools/con-ron" && cargo build --release --locked --bin con-ron)

git clone --quiet https://github.com/leanprover/con-leche.git "$tools/con-leche"
git -C "$tools/con-leche" checkout --detach 5dc36dc15b7bee891a02406b78a8ac816a47baad
(cd "$tools/con-leche" && lake build con-leche)

python3 -B crosscheck.py "$tools"
```

[The script](crosscheck.py) assumes Linux with merged `/usr`, bubblewrap and the installed Lean distribution's `leanexport` tool. It checks the source digest, the recorded Git revisions and changes to tracked files. The extra compilers and checkers run without network access.

1. Recompile the published file in an empty directory with only the pinned libraries and Lean on the import path. The reference files are absent.
2. Replay the module with `leanchecker` and lean4lean. Print the axioms of each claim and check that every axiom declaration in the imported environment comes from Lean's `Init` modules.
3. Export the four claims and dependencies with `leanexport` and compare the SHA-256 digest with an export of the Lake build. Both recorded exports were 121,881,125 bytes.
4. Compile the reference separately using only the pinned test files. Run con-ron and con-leche with `--verified --compare`. Each must justify all four reference statements using the solution.

The comparison checks the formal statements. Assessing whether these statements capture the original mathematical question still requires reading the definitions.
