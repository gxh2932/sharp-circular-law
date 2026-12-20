# Review of the sharp criterion and the loss estimate

[SharpStatement.lean](SharpStatement.lean) puts the results in counting
form. Its first block defines the sample, normalization, spectral tests
and regularization loss using Lean and mathlib operations. The next
block proves equivalences with the library. The final block states the
theorems in the notation of the first block.

The [preprint](../research/divergent/divergent.pdf) explains the
mathematics. This review is for checking the translation of the claims.
The [review map](../research/divergent/REVIEW_MAP.md) links all 20 labeled results to the proof files.

## Direct statements for the circular-law paper

| Declaration in `SharpStatement` | What it asserts |
|---|---|
| `count` | The number of Boolean samples equals binom(n,d)^n. |
| `positive_count` | That count is positive for d ≤ n. |
| `sharp` | For eventually interior degrees, the circular law in probability is equivalent to both degree and codegree tending to infinity. |
| `shifted` | At each fixed nonzero complex shift, singularity or a deviation of the log determinant divided by n has probability tending to zero. |
| `singular` | For d → ∞ and log n − d → ∞ the unscaled matrix is singular with probability tending to one while its normalized spectrum has the circular limit. |
| `sublinear_nullity` | Given a positive integer sequence k with k/n → 0, one divergent sparse degree sequence gives both the circular limit and complex nullity at least k with probability tending to one. |
| `sparse_loss` | For every deterministic sequence tending to zero, the loss in degree normalization vanishes in probability. |
| `aggregate` | In variance normalization the loss is at most any given tolerance throughout a sufficiently small fixed interval, with probability tending to one. |
| `sparse_loss_iff` | In sparse degree normalization, the loss for a deterministic real sequence of radii converges in probability to zero exactly when the radii tend to zero. |
| `absolute` | The shifted singular values have a uniformly small absolute logarithmic tail in probability at every density satisfying the degree condition. |
| `sparse_aggregate` | The simultaneous interval estimate with the sparse degree normalization. |
| `variance_loss_iff` | The exact deterministic scale criterion with the variance normalization. |
| `sparse_absolute` | The absolute logarithmic tail estimate with the sparse degree normalization. |

## Sample and probabilities

A sample is a Boolean matrix A with n rows and n columns. For every
row, the sum of the Boolean entries converted to natural numbers is d.
The diagonal is included. There is no column-sum restriction. Every
sample is assigned mass 1 / binom(n,d)^n. The denominator is proved
equal to the exact number of samples by `count`, and `positive_count`
proves positivity when d ≤ n. A matrix is in bijection with the tuple
of its row supports. Consequently the probability of each tuple is the
product of n copies of 1 / binom(n,d). The bridge `probability_eq`
works for any event.

The statement `sharp` assumes 0 < d(n) < n eventually. This rules out
a zero normalization or empty sample space in the tail of the sequence.
The two divergent degree conditions already imply this assumption.
For the sparse specialization, d(n) → ∞ and d(n)/n → 0 imply it too.
No monotonicity in n is used.

## Spectrum and shifts

The normalization in `normalized` divides each entry by
√(d(n−d)/n). The bridge `normalized_eq` identifies this with the
library's reciprocal-scalar convention. The alternative `byDegree`
divides by √d. This second normalization appears in the sparse loss
statements.

The test `bad` quantifies over real functions on the complex plane
with absolute value at most one and Lipschitz constant at most one.
The function may depend on the matrix. The empirical average uses
the multiset of characteristic roots with algebraic multiplicities.
The target is the integral over the closed unit disk for ordinary
area measure, divided by π. The bridges `diskIntegral` and `bad_iff`
check the normalization and the strict inequality against the supremum
in [Statement.lean](CircularLaw/Statement.lean). The quantifier over
all tolerances is outside the limit of probabilities.

For z fixed and nonzero, the target in `shifted` is (|z|²−1)/2 on the
closed disk and log |z| outside. All assertions involving logarithms of
singular values or shifted determinants explicitly count a singular
matrix as a failure. Lean's values of log 0 and 1/0 therefore cannot
create success. No uniformity in z or n-dependent choice of z is claimed.
The singularity result uses the determinant of the original Boolean
matrix mapped to complex entries.

## Corollary 1.4

The target sequence k is fixed before the degree sequence d is chosen. It need
only be eventually positive. The same d occurs in both limits. The probability
counts the event that the complex kernel of the raw matrix has dimension at
least k(n). This bound concerns independent kernel vectors. It makes no claim
that the nullity equals k(n) or that a single choice of d works for all k.

[SublinearNullity.lean](CircularLaw/SublinearNullity.lean) chooses the natural
floor of half the natural logarithm of n/k(n). Values at finitely many small
dimensions do not affect the limits. The proof first bounds kernel dimension
by counting zero columns, then shows that the mean number of such columns is
eventually at least twice the target. Relative concentration gives the result.

## Regularization loss

The eigenvalues in `loss` are those of B B*, so the denominators are
the squared singular values of B. The squared parameter is divided by
each eigenvalue before adding one and taking the real logarithm. The
sum is divided by 2n. In `aggregate`, the radius is chosen after the
tolerance and before the dimension. Its failure event contains an
existential quantifier over all parameters in the interval. This gives
a simultaneous conclusion even though the statement for shifts is
pointwise. The test in `absolute` takes the square root before applying
the logarithm. The average is over all n indices, with zeros in the
sum outside the specified tail.

## Reproduction

[PlainModel.lean](PlainModel.lean) states all thirteen propositions with only
mathlib imported. In [Comparison.lean](Comparison.lean), the proof of each
proposition is the corresponding theorem in [SharpStatement.lean](SharpStatement.lean).
The assignment relies on definitional equality. The two versions share the
same mathematical design. A reader must still check that the definitions
describe the intended model and conclusions.

See the [build and audit instructions](README.md) and the
[record of the release checks](../verification/README.md).
