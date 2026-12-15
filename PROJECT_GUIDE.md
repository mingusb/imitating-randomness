# Imitating randomness with pseudorandomness

*A restricted analogue of P versus NP*

**Brian Mingus** · Cognatory, LLC · <brian@cognatory.com> · December 2026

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

Section 7 proves this restricted comparison with a fixed, rereadable certificate. Every read of the certificate counts. Ordinary polynomial multiplication already solves the problem in polynomial time. [P versus NP](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) remains open.

## The paper and the code

Sections 1–5 present the rule, the proof and the conversion to a prescribed output length. The index in Section 6 links directly to the syntax-highlighted Lean source on pages A1–A18.

- Section 7 asks how much of a certificate the reader must inspect and when rereading it is necessary.
- Sections 8–9 apply the bound to indexing, lossless compression, counting and selection. A separate algebraic argument gives the exact number of independent parity constraints the construction always meets.
- Section 10 studies repeated observations, adaptive sampling and limited disclosures from stored data.
- Sections 11–12 use the same sequence of fair tosses in a stopping game and a Bell test. In both examples the seed determines the tosses.
- Section 13 explains the resource limits behind these comparisons.

- [The original statement](proof/BinaryStretch.lean#L99) uses bit vectors and an integer count. [The final theorem](proof/BinaryStretch.lean#L1177) proves it.
- [The PaperLib formulation](proof/BinaryStretch.lean#L132) uses decision branching programs. [The equivalence](proof/BinaryStretch.lean#L1172) connects the two formulations.
- [The verification records](proof/verification/) include the dependency and axiom audits, two six-checker runs, two module replays and the separate con-leche and con-ron comparisons. The checks cover the core theorem. The discussion contains written deductions.
- [The manuscript sources](manuscript/) include the LaTeX, vector figures and appendix builder. [Build instructions](manuscript/README.md) explain how to reproduce the PDF.

The formalization uses [Formal Papers and PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) and Lean 4.36.0.
