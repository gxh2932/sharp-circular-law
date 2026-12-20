# How sparse can the rows be?

**In the sparse regime, any degree sequence tending to infinity works.**
There is no smallest positive power of a logarithm to find. If the degree
stays bounded along even one infinite subsequence, the circular law fails.

This preprint extends the
[logarithmic-degree result](https://doi.org/10.5281/zenodo.23289935)
to the exact threshold. The main results have Lean proofs. See
[Section 11](divergent.pdf#page=22) for the scope of verification and the AI disclosure.

## The model and the exact answer

In an $n$ by $n$ zero-one matrix $M$, choose exactly $d=d(n)$ ones in
each row, uniformly and independently from row to row. The diagonal is
eligible. The column sums are random. Assume $1\le d<n$ eventually and put
$X=M/\sqrt{d(1-d/n)}$.

Give each eigenvalue of $X$ mass $1/n$, counting algebraic multiplicity.
These random measures converge in probability to uniform area measure on
the unit disk **if and only if**

$$
\min\{d(n),n-d(n)\}\longrightarrow\infty.
$$

Both the number of ones and the number of zeros per row must grow without
bound. Neither monotonicity nor a limiting row density is needed.

| Number of ones per row | Circular limit? | Reason |
|---|---|---|
| $7$ | No | The number of ones stays bounded. |
| $\lceil\log\log\log n\rceil$ | Yes | The degree diverges, however slowly. |
| $\lceil(\log n)^{1/3}\rceil$ | Yes | Every fixed positive power works. |
| $\lfloor n/2\rfloor$ | Yes | Both counts grow linearly. |
| $n-\lceil\log\log n\rceil$ | Yes | The number of zeros still diverges. |
| $n-1$ | No | There is only one zero per row. |
| $7$ at square dimensions and $\lfloor n/2\rfloor$ elsewhere | No | The square dimensions give a bounded subsequence. |

Only sufficiently large dimensions matter in the table. The theorem
does not give a dimension at which a numerical plot should look circular.

## Why zero columns do not settle the question

The number $Z$ of empty columns has mean $\mu=n(1-d/n)^n$ and variance
at most $\mu$. If $d\to\infty$ and $\log n-d\to\infty$, then $Z$ tends
to infinity in probability, while $Z/n$ tends to zero. A single empty
column forces singularity. Even many such columns can account for a
vanishing fraction of the spectrum. For example, the triple-logarithm
sequence above is singular with probability tending to one and has the
circular limit.

If $d$ is bounded, empty columns have positive expected density. When
$n-d$ is bounded, all-one columns play the same role. Repeated columns
force a large kernel. Section 2 of the note gives a quantitative test for
the resulting excess mass at zero.

## How large can the kernel be?

Corollary 1.4 lets us prescribe any positive integer lower bound $k(n)=o(n)$.
For example, take $k(n)=\lfloor n/\log n\rfloor$ for large $n$. Choosing
$d=\lfloor\tfrac12\log(n/k(n))\rfloor$ yields the circular law while
the matrix has at least $k(n)$ independent kernel vectors with probability
tending to one. The degree sequence depends on the target. Each empty column
gives a different coordinate vector in the kernel.

A fixed positive fraction of the dimension would be impossible. The
multiplicity of zero as an eigenvalue is at least the nullity, and uniform
area measure on the disk assigns zero mass to the origin.

## What made the proof work

The proof studies $X-zI$ one fixed nonzero complex shift $z$ at a time.
Once some entries of a row are known, it might have spent its entire
quota of ones. The next column then has no randomness in that row.

The key step is to reserve a block of unused labels and mark the rows
hitting it. Each marked row gets a fresh independent replacement in
a reference matrix that samples from outside the block. Every unmarked
row already has that conditional distribution. The reference matrix
is therefore independent of the marks. This allows a sampling estimate
on its singular subspace. A comparison transfers the estimate to the
original matrix. Sections 6–8 give the details.

## What the loss estimate says

For a fixed nonzero shift $z$, let $s_i$ be the singular values of
$B=X-zI$. Regularization replaces $s_i$ by $\sqrt{s_i^2+\eta^2}$.
When $B$ is invertible this increases the average logarithm by

$$
L_\eta(B)=\frac{1}{2n}\sum_i\log\left(1+\frac{\eta^2}{s_i^2}\right).
$$

Theorem 10.1 gives one radius for each error tolerance. With probability
tending to one, the loss stays below that tolerance throughout the
interval around zero with that radius. A singular matrix counts as
a failure. For deterministic $\eta_n$, the loss tends to zero in
probability exactly when $\eta_n\to0$. The result also applies to
$M/\sqrt d-zI$ when $d\to\infty$ and $d=o(n)$.

## Where to check

* [Preprint](divergent.pdf) with the [LaTeX source](divergent.tex)
* [Review map for all 20 labeled results](REVIEW_MAP.md)
* [Direct counting formulation](../../formalization/SharpStatement.lean) and [statement review](../../formalization/SHARP_STATEMENT_REVIEW.md)
* [Sparse proof](../../formalization/DIVERGENT_PROOF.md) and [all-density proof](../../formalization/DENSE_PROOF.md)
* [Build and audit instructions](../../formalization/README.md)
