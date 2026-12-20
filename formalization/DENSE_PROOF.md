# Exact criterion at all densities

For independent uniform row supports of size d(n), the number of ones and
the number of zeros in each row must both tend to infinity. This condition
is also sufficient. The complete statement in
[SharpCriterion.lean](CircularLaw/SharpCriterion.lean) is

```lean
theorem circular_law_iff (d : ℕ → ℕ) (hv : ∀ᶠ n in atTop, d n ≤ n) :
    CircularConvergence d ↔ Tendsto (fun n => min (d n) (n - d n)) atTop atTop
```

This theorem uses the original [definitions](CircularLaw/Statement.lean).
Write M for the indicator matrix and v = d(1−d/n). The empirical measure
places mass 1/n at each eigenvalue of M/√v, with algebraic multiplicity.
Convergence means that for every ε > 0, the probability that its
bounded-Lipschitz distance from uniform area measure on the closed unit
disk exceeds ε tends to zero. The model includes the diagonal. The
assumption on validity keeps the row sample space nonempty eventually.

At d = 0 and d = n the usual normalization is undefined. Lean uses
totalized division, so the normalized matrix on these boundary cases
is zero. For a convention using ordinary real division one can assume
0 < d(n) < n eventually. The sufficient condition implies this and
the conclusion is unaffected by the convention for finitely many n.

## Fixed nonzero shifts

The same [file](CircularLaw/SharpCriterion.lean) proves
`CircularLaw.shifted_log_determinant_limit`. Fix z ≠ 0. Write U(z) for
the integral of log|z−w| against uniform probability on the disk and
H = M/√v − zI. For every ε > 0, as min(d,n−d) tends to infinity,

    P(det H = 0 or |log|det H| / n − U(z)| > ε) → 0.

The zero event is explicit because Lean's real logarithm has a value
at zero. This is a separate assertion for each fixed shift. At z = 0,
[ZeroColumns](CircularLaw/ZeroColumns.lean) shows that the matrix can
instead be singular with high probability.

## Route through the proof

1. For 2d ≤ n and d → ∞, first bound the logarithmic loss of all small
   singular values for any normalization c between √d/2 and √d.
   The [progressive exposure proof](DIVERGENT_PROOF.md) supplies the
   intermediate ranks at degrees up to r = ⌈n^(2/3)⌉.
2. For sparse divergent sequences use the full regularized comparison
   with independent Bernoulli entries. This gives the log-determinant
   limit under normalization √d.
3. Set a = min(d,r). This is a sparse divergent sequence. Compare the
   actual degree d at normalization c = √v to a fresh sample of degree
   a at normalization c₀ = √a. The comparison also handles a = d.
   [DenseHalf](CircularLaw/DenseHalf.lean) uses the log limit to get
   the circular law up to half density.
4. When d > n/2, complement each row and account for one exchanged
   eigenvalue. The [converse](DIVERGENT_PROOF.md#sharpness) detects
   a positive mass at zero along any bounded subsequence of min(d,n−d).
   This argument permits arbitrary changes of density with n.

## Logarithmic comparison with a sparse reference

For H = M/c − zI the regularized potential is (1/2) log det(HH* + η²I),
divided by n when taking the limit. Here * denotes conjugate transpose.
For both degree d and its reference a use the normalized level
η = d^(−7/24).

### Removing the regularization

[DenseMinimum](CircularLaw/DenseMinimum.lean) proves the raw minimum
bound at τ = exp(−3,000,000,000 (log n)^5) for all divergent
d ≤ n/2 and all shifts ζ with 1 ≤ |ζ| ≤ d/16 eventually. This
includes ζ = cz and c₀z at their respective degrees. Degrees at most
exp(−256)n use the previous [terminal proof](CircularLaw/DivTerminal.lean).
At larger degrees the same spread conclusion starts from a single
large coordinate. On the right, transposing two column labels in
each row gives a test with probability bounded below by d/n.
On the left, resample one row by choosing d disjoint pairs and
taking one coordinate of each pair by independent fair coins.
The d second endpoints reveal all d independent bits. See
[DenseRight](CircularLaw/DenseRight.lean), [DenseLeft](CircularLaw/DenseLeft.lean),
[DenseWindow](CircularLaw/DenseWindow.lean) and
[DenseSpread](CircularLaw/DenseSpread.lean).

[DivBaseLaw](CircularLaw/DivBaseLaw.lean) places all but
q = ⌈n/d^(1/8)⌉ singular values of M − czI above d^(1/4), except on
a negligible event. Above r this estimate and the minimum bound give an average
logarithmic loss of at most

    2 · 4,000,000,000 (log n)^5 / n^(1/12).

Indeed d^(1/8) ≥ n^(1/12). At or below r the intermediate ranks give the
vanishing bound in [DivRankRates](CircularLaw/DivRankRates.lean).
[DenseTail](CircularLaw/DenseTail.lean), [DenseBad](CircularLaw/DenseBad.lean)
and [DenseLoss](CircularLaw/DenseLoss.lean) prove the combined limit,
including sequences crossing r infinitely often.

At either degree b ∈ {a,d} and scale cᵦ ≤ √b, the raw regularization
is cᵦη. Its ratio to b^(1/4) is at most d^(−1/24).
[DenseGap](CircularLaw/DenseGap.lean) shows that this ratio plus the
average loss bounds the error of regularization outside the minimum event.

### Centering, replacing rows and restoring the mean

First subtract the constant mean d/(nc) from every entry of H.
For a row of the centered matrix, the Schur complement expresses
its regularized log increment using a positive contraction P fixed
by the other rows. Let u = −z eᵢ be the deterministic row shift.
The corresponding independent Bernoulli row has root-mean-square
distance D with

    D² = η² + w Re tr(P) + Re ⟨Pu,u⟩.

Here w = 1/n at degree d and w = (1−a/n)/n for the reference.
The two log scales differ by at most 2a/n.
[DenseMoment](CircularLaw/DenseMoment.lean) bounds the absolute
difference between the raw Bernoulli mean and root-mean-square
distance by 6, using the variance of the squared distance.
[DenseRescale](CircularLaw/DenseRescale.lean) and
[DenseCompare](CircularLaw/DenseCompare.lean) combine this with the
slice absolute moment. Each centered row replacement has expected
absolute log error bounded by

    2 (288 √log(ed) + 6) / ((√a / 2) η) + 2a/n.

This tends to zero since a ≥ d^(2/3) and √a η ≥ d^(1/24). The full normalized comparison
has the same bound by telescoping, as shown in
[DenseHybrid](CircularLaw/DenseHybrid.lean).

For the centering correction, let A and B be the uncentered and
centered shifted matrices, with constant row sums s and t.
Append a row of entries t/√n to A* and a row of entries s/√n to B*.
The two new column Gram matrices agree. The log cost of each
centering correction before division by n is at most
log((η + |z| + n)/η). See [DenseGram](CircularLaw/DenseGram.lean),
[DenseCenter](CircularLaw/DenseCenter.lean) and
[DenseRestore](CircularLaw/DenseRestore.lean).
[DenseRates](CircularLaw/DenseRates.lean) checks the limits.

### Transfer to the actual spectrum

[DenseTransfer](CircularLaw/DenseTransfer.lean) obtains the
reference limit using [DivReduction](CircularLaw/DivReduction.lean)
and the Bernoulli log limit. The latter comparison uses the distinct
raw regularization a^(1/8). [DenseLogLimit](CircularLaw/DenseLogLimit.lean)
transfers it to M/√v for every fixed nonzero z, and
[DenseLogTail](CircularLaw/DenseLogTail.lean) includes the zero event.
For 2d ≤ n the squared Frobenius norm of M/√v divided by n is at most 2.
The checked hermitization criterion then gives the circular law.

For the final complement step [DenseExchange](CircularLaw/DenseExchange.lean)
proves a characteristic-polynomial identity. If A and B have constant
row sums s and t and differ by the matrix of entries (s−t)/n, then

    charpoly(A)(X)(X−t) = charpoly(B)(X)(X−s).

Take A = M/√v and B = −(J−M)/√v, where J has all entries equal to one.
[DenseReflection](CircularLaw/DenseReflection.lean) proves invariance of
the disk integral under negation and bounds the single-root exchange.
The bounded-Lipschitz error is at most 2/n. For fixed z, both |z−s|
and |z−t| eventually lie between 1 and 2n. The zero events therefore
match exactly, and the normalized logarithms of nonzero determinants
differ by at most log(2n)/n. See [DenseOutlier](CircularLaw/DenseOutlier.lean)
and [DenseFullTail](CircularLaw/DenseFullTail.lean).
The [final proof](CircularLaw/SharpCriterion.lean) uses the exact
complement bijection on the uniform sample spaces.

## Arbitrary regularization scales

For either B = M/√v − zI, or B = M/√d − zI in the sparse regime,
the average loss is the sum of log(1 + η²/sᵢ²) divided by 2n.
Here sᵢ are the singular values of B and any zero counts as failure.
For fixed z ≠ 0, [RegularizationLaw](CircularLaw/RegularizationLaw.lean)
chooses one radius r > 0 for each error tolerance. With probability
tending to one all parameters |η| ≤ r work simultaneously. In the
sparse case the normalized regularized comparison is now performed
at raw radius r√d. For the reference degree and complement steps
the error bounds at fixed r still vanish. The limiting ordinary
log determinants agree, which transfers the small regularization
loss from the Bernoulli reference.

The converse uses a bounded mean singular value, including when
d approaches n. For d > n/2 interlacing with the reflected complement
bounds all but the first singular value. The first is O(n) by the
Frobenius norm. Thus at least half the singular values are bounded
by a constant depending only on z. A radius bounded away from zero
forces a positive loss on that fraction. [LossCriterion](CircularLaw/LossCriterion.lean)
proves the equivalence and controls the full absolute logarithmic tail.

## Verification scope

The library and its pinned dependencies supply the proofs, including the
dense regime. The criterion is imported by [CircularLaw.lean](CircularLaw.lean)
and checked in [Audit.lean](Audit.lean). For the direct counting formulation,
see [SharpStatement.lean](SharpStatement.lean). The [preprint](../research/divergent/divergent.pdf)
and this guide describe the argument in prose. Their correspondence with
the formal definitions requires mathematical review.
