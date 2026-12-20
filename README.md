# The sharp degree criterion for the circular law with independent row slices

**Griffin P. Hurt · Preprint v1.1 · December 20, 2026**

[Research page](https://gxh2932.github.io/sharp-circular-law/) · [Read the paper](research/divergent/divergent.pdf) · [Zenodo v1.1](https://doi.org/10.5281/zenodo.25461234) · [alphaXiv](https://www.alphaxiv.org/abs/2612.sharp-circular-law) · [Examples](research/divergent/RESULTS.md) · [Proof map](research/divergent/REVIEW_MAP.md) · [Lean instructions](formalization/README.md) · [BibTeX](citation.bib)

Choose exactly $d$ ones uniformly and independently in each row of an $n$ by $n$
matrix $M$. The diagonal is eligible and the column sums are unrestricted.
For $1\le d<n$, the empirical eigenvalue measure of $M/\sqrt{d(1-d/n)}$
converges in probability to the uniform law on the unit disk exactly when

$$
\min\{d,n-d\}\longrightarrow\infty.
$$

For example, $d=\lceil\log\log\log n\rceil$ works even though the matrix
is singular with probability tending to one. The paper also proves a
logarithmic determinant limit at every fixed nonzero shift and controls the
loss from regularization at every vanishing scale.

**New in v1.1.** For each positive integer sequence $k(n)=o(n)$, a choice
of divergent sparse degree gives the circular limit while the nullity is at
least $k(n)$ with probability tending to one. See Corollary 1.4 and its
[Lean proof](formalization/CircularLaw/SublinearNullity.lean).

## Reading the proof

* The [direct counting statements](formalization/SharpStatement.lean) use Boolean matrices with explicit row sums. The [guide](formalization/SHARP_STATEMENT_REVIEW.md) explains the quantifiers, normalization and singular events.
* The [sparse proof](formalization/DIVERGENT_PROOF.md) develops the singular-value estimates. The [all-density proof](formalization/DENSE_PROOF.md) explains the transfer to the variance normalization and the complementary degrees.
* The [verification record](verification/README.md) distinguishes the formal statements from the prose. From this directory, `python3 verification/check_snapshot.py` checks the distributed files without invoking Lean. See the [reproduction instructions](formalization/README.md) to run Lean.

To compile the [manuscript](research/divergent/divergent.tex) with Tectonic, run
`cd research/divergent` and then `tectonic divergent.tex`. References are included
in the source. No external bibliography or earlier repository is needed.

## Earlier work

[Logarithmic-degree research page](https://gxh2932.github.io/circular-law-independent-row-slices/) · [Earlier repository](https://github.com/gxh2932/circular-law-independent-row-slices)

The [earlier preprint](https://doi.org/10.5281/zenodo.23289935) assumes $C_*\log n\le d=o(n)$ for a sufficiently
large constant. The present work removes this lower bound and gives the
criterion at both endpoints. It addresses the conjecture in §10.3 of the earlier
preprint and [Li, Litvak and Yu, Conjecture 3.9](https://arxiv.org/pdf/2604.10446v2#page=17)
under their convention $d\le n/2$.

## Author contributions and AI use

Griffin P. Hurt directed the research, prompted the AI systems and contributed ideas. AI systems performed most of the mathematical development and drafting. OpenAI Codex assisted with the literature review, proof development, Lean formalization, manuscript preparation and internal checks for this work. This preprint has not been peer reviewed.

## Citation and licensing

Griffin P. Hurt. *The sharp degree criterion for the circular law with independent row slices*. Preprint v1.1 (2026). [10.5281/zenodo.25461234](https://doi.org/10.5281/zenodo.25461234).

You are welcome to use the proof guides and examples in teaching, check the arguments and build on the results.

[CC BY 4.0 for the manuscript and original documentation](LICENSE-MANUSCRIPT) · [Apache 2.0 for code](formalization/LICENSE) · [Scope and notices](COPYRIGHT.md)
