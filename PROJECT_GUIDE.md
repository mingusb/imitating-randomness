# Imitating randomness with pseudorandomness

*A restricted analogue of P versus NP*

**Brian Mingus** · December 2026

[Read the white paper](Imitating-Randomness.pdf) · [Read the Lean proof](proof/BinaryStretch.lean) · [Verify the result](proof/README.md)

I give you a uniformly random string and the rule I use to extend it. Then I show you the extra bits. Did I use the rule, or did I toss a fresh coin for each bit?

You could apply the rule and compare the answers. How much time and memory does that take?

In [§1.2 of their 2012 paper](https://www.cs.columbia.edu/~atw12/papers/linearlength14.pdf#page=4), Andrej Bogdanov, Periklis Papakonstantinou and Andrew Wan asked whether a generator could save a fixed fraction of the randomness when a program can choose which bit to read next and return to any bit. Their result for adaptive programs used a sufficiently large alphabet. **Two symbols suffice.**

## The result

Fix a positive integer $K$. For all sufficiently large seed lengths $m$, the generator shows the observer all $m$ seed bits and appends $b=\lfloor m/C\rfloor$ bits, where $C$ depends only on $K$. Give the observer $Km$ reads and $b+1$ bits of state. For a uniform seed $X$, independent uniform bits $U$, and the generated suffix $F(X)$, every such branching program $A$ satisfies

$$
\left|\Pr[A(X,F(X))=1]-\Pr[A(X,U)=1]\right|\le 2^{-2(b+1)}.
$$

The observer can read every bit. The proof splits each run into two groups of steps. Each group misses many positions, and a short record suffices to reproduce the split.

![Four successive shifts of one selection pattern along a binary mask give the output bits 1, 1, 1 and 0.](manuscript/figures/window.svg)

The dots show how the rule works at a small size. The guarantee is asymptotic. For $K=1$, one sufficient seed length is $18\cdot 2^{1870}$ bits. The proof gives no practical cryptographic guarantee at the scale of the example.

## Checking versus solving

Is the first extra bit zero? With a written calculation a reader can check the answer exactly. Take away the calculation and a reader with the same memory and read limits can barely beat a coin toss on random inputs. Almost every yes input forces the checker to inspect a number of certificate bits proportional to the input length.

Page 6 proves this restricted comparison with a fixed, rereadable certificate. Every read of the certificate counts. Ordinary polynomial multiplication already solves the problem in polynomial time. [P versus NP](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) remains open.

## The paper and the code

The first five pages explain the construction, the proof and the conversion to a prescribed output length. Pages 6–8 develop consequences for checking answers, storing an index, testing data, searching Boolean assignments and simulating a Bell test when the devices share the seed that determines the settings. The index on page 5 links directly to the complete, syntax-highlighted Lean source on pages A1–A18.

- [The original statement](proof/BinaryStretch.lean#L99) uses bit vectors and an integer count. [The final theorem](proof/BinaryStretch.lean#L1177) proves it.
- [The PaperLib formulation](proof/BinaryStretch.lean#L132) uses decision branching programs. [The equivalence](proof/BinaryStretch.lean#L1172) connects the two formulations.
- [The verification records](proof/verification/) include the dependency and axiom audits, two six-checker runs, two module replays and the separate con-leche and con-ron comparisons. The checks cover the core theorem. The discussion contains written deductions.
- [The manuscript sources](manuscript/) include the LaTeX, vector figures and appendix builder. [Build instructions](manuscript/README.md) explain how to reproduce the PDF.

The formalization uses [Formal Papers and PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) and Lean 4.36.0.
