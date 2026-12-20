# Diverging degrees

This extends the [earlier result](https://doi.org/10.5281/zenodo.23289935). The independent
row supports have fixed cardinality d. We write M for their indicator matrix
and work with the raw shift A = M − z√d I for each fixed complex z ≠ 0.
All probabilities below use the actual product of the uniform slice laws.

## Sparse theorem

[DivergentCircularLaw.lean](CircularLaw/DivergentCircularLaw.lean) proves

```lean
theorem sparse_divergent_circular_law (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) : CircularConvergence d
```

Thus d may diverge arbitrarily slowly. For example, one can round up
a positive iterated logarithm of any fixed depth. The conclusion uses
the original matrix normalization by √(d(1−d/n)), characteristic roots
with algebraic multiplicity, and convergence in probability of the
bounded-Lipschitz distance to uniform area measure on the unit disk.
The [definitions](CircularLaw/Statement.lean) are shared with the earlier logarithmic-degree theorem.

The [all-density argument](DENSE_PROOF.md) also covers this sparse case.
Its main input is a bound on the *average* logarithmic loss from small
singular values. Below we describe the two scales used in that bound
and how they handle arbitrary slow divergence. The same estimates work
for the raw shift A = M − czI when √d/2 ≤ c ≤ √d. The sparse
Bernoulli comparison initially takes c = √d.

## Minimum estimate

[DivMinimumLaw.lean](CircularLaw/DivMinimumLaw.lean) proves
`CircularLaw.Divergent.minimum_limit`. If d → ∞ and d/n → 0, then

    P(s_min(A) ≤ exp(−3,000,000,000 (log n)^5)) → 0.

The cutoff is in raw singular value units. The numerical constant
simplifies the growth estimates. The proof does not optimize it.

* [DivRightExpansion](CircularLaw/DivRightExpansion.lean) uses both the
  diagonal shift and exterior singleton rows. It handles the one missing
  row in the rectangular comparison. [DivLeftExpansion](CircularLaw/DivLeftExpansion.lean)
  uses the occupancy of the columns seen by a set of rows.
* [DivGrowth](CircularLaw/DivGrowth.lean) iterates those witnesses.
  [DivVolume](CircularLaw/DivVolume.lean) controls the total load of sets
  of columns. The resulting loss depends on the initial support size.
* [DivPatterns](CircularLaw/DivPatterns.lean),
  [DivComplexTests](CircularLaw/DivComplexTests.lean), and
  [DivCoinPrediction](CircularLaw/DivCoinPrediction.lean) count possible
  threshold patterns and bound the probability of predicting independent
  swaps. [DivWideProbability](CircularLaw/DivWideProbability.lean) and
  [DivRightSpread](CircularLaw/DivRightSpread.lean) turn the growth estimate
  into spread over a fixed positive fraction of the coordinates.
* [DivLeaveOne](CircularLaw/DivLeaveOne.lean) and
  [DivMinimumTransfer](CircularLaw/DivMinimumTransfer.lean) compare the
  left approximate kernel with right normals after deleting a row.
  The omitted row is independent of its normal. Averaging over the many
  available coordinates on the left avoids a factor n in the failure bound.
  [DivTerminal](CircularLaw/DivTerminal.lean) gives the finite estimate.

## Full matrix comparison

[DivRidgeIncrement](CircularLaw/DivRidgeIncrement.lean),
[DivRidgeFull](CircularLaw/DivRidgeFull.lean), and
[DivRidgeLaw](CircularLaw/DivRidgeLaw.lean) compare the entire regularized
potential at η = d^(1/8). For a single row the two regularized distances
are at least η. Applying the log Lipschitz bound and centering each distance
at the common Bernoulli reference gives an expected absolute difference
at most 576√log(ed)/η. The same bound holds for the normalized potential
difference after telescoping over the n rows.

[DivRidgeGap](CircularLaw/DivRidgeGap.lean) bounds the per-value error for
s > 0 by η/L + max(0, log L − log s). With L = d^(1/4), the first term
vanishes. [DivBulk](CircularLaw/DivBulk.lean) and
[DivMeanLoss](CircularLaw/DivMeanLoss.lean) discharge the remaining error
for Bernoulli using the checked logarithmic uniform-integrability theorem.

[DivReduction](CircularLaw/DivReduction.lean) gives
`CircularLaw.Divergent.circular_of_tail`. It requires just divergence,
sparsity, and the following condition for each fixed z ≠ 0, called
`SliceTail d z`. The mean over the singular values of A of
max(0, (log d)/4 − log s) tends to zero in probability. The determinant
zero event is handled separately by the minimum estimate. [DivIntermediate](CircularLaw/DivIntermediate.lean) proves this
condition given the rank estimates below.
[DenseLoss](CircularLaw/DenseLoss.lean) proves it more generally.
[DenseTransfer](CircularLaw/DenseTransfer.lean) uses the same comparison
to obtain the full log-determinant limit for the normalization √d.

## Intermediate ranks

[DivIntermediate](CircularLaw/DivIntermediate.lean) proves
`circular_of_ranks`. Write q = ceil(n/d^(1/8)) and K = ceil(n^(3/4)).
For d ≤ ⌈n^(2/3)⌉, with singular values in decreasing order, the estimate at
each K ≤ k < q is that all but the bottom k values are at least

    d^(1/4) exp(−sqrt(n/k))

except with probability at most 2 exp(−k²/(1024 n)). At k = q the
threshold is d^(1/4). [DivSumTail](CircularLaw/DivSumTail.lean) and
[DivTailRates](CircularLaw/DivTailRates.lean) sum the error, using the
minimum below K. The conclusion is convergence in probability.
This version uses a square root in the exponent for simpler summation.

The following pieces of the rank argument are proved in Lean.

* [DivBaseLaw](CircularLaw/DivBaseLaw.lean) proves the starting bound
  at q and above in visible square prefixes. [DivVisibleProjection](CircularLaw/DivVisibleProjection.lean)
  handles the restriction to visible columns inside the original sampling
  law. The distance bound and deletion of exceptional rows give the
  estimate through the negative second moment.
* [DivIncrement](CircularLaw/DivIncrement.lean) bounds the cost of gaining
  one rank, using the regularized prefix in [DivSoftInsertion](CircularLaw/DivSoftInsertion.lean).
  A single [subspace test](CircularLaw/DivProbe.lean) handles all
  admissible ranks. [DivDeterministic](CircularLaw/DivDeterministic.lean)
  gives the deterministic step with up to floor(k/32) failed pairs.
* [DivRankConcentration](CircularLaw/DivRankConcentration.lean) converts
  a probability of at least one half at k/2 to the exponential error at k
  by interlacing on common rows and a finite-product concentration bound.

## Testing each newly exposed column and row

Rows are independent d-subsets of a population of N labels. A visible
square of order s uses only the first s rows and a fixed injection of s
column labels. The induction keeps the original dimension n fixed and
permits changes in both N and s. All singular values below use raw units.
Let G = 10¹², w = exp(−√(n/(Gk))), and u = floor(k/32).
The subspace test uses the last u directions of a square prefix, with an
extra direction for the rectangular right kernel. A test can fail only
if the singular value at zero-based index s−u and the projection norm of
the inserted vector are both below w³², or the size cap is exceeded.

* [DivStepSpread](CircularLaw/DivStepSpread.lean) proves that near-kernel
  vectors with a small initial spread have at least βN large coordinates
  on the left, and at least βN deviations from each common value on the
  right. Here β = exp(−512). [DivStageBasis](CircularLaw/DivStageBasis.lean)
  supplies an orthonormal basis with that initial spread.
  [DivFreshRow](CircularLaw/DivFreshRow.lean) extends the right vectors
  by zero and uses fixed-weight row anti-concentration.
* For a column, [DivExposure](CircularLaw/DivExposure.lean) gives the
  conditional probability qᵢ of its entry in row i. It equals the residual
  degree divided by N−s. The rows remain independent given the visible
  supports. For the left singular subspace V, focus on labels i with
  ‖Pᵥ eᵢ‖ ≥ w¹⁰. [DivSignProjection](CircularLaw/DivSignProjection.lean)
  uses random signs on a basis of V to reduce the vector test to scalar
  tests. [DivUnequalBall](CircularLaw/DivUnequalBall.lean) allows distinct
  qᵢ, including zero. [DivColumnProbe](CircularLaw/DivColumnProbe.lean)
  bounds the failure probability once the sum of qᵢ over the focused labels
  exceeds a fixed constant.
* Choose one block D of ceil(Hk/d) unused positions, H = 10²⁴/β. Its
  sample I consists of rows meeting D. [DivBlockMass](CircularLaw/DivBlockMass.lean)
  shows that a small focused sum rarely permits k/512 focused hits.
  [DivSwapReference](CircularLaw/DivSwapReference.lean) exchanges each
  non-hit row with a uniform d-subset of the labels outside D. This
  involution preserves the joint uniform law. It yields a reference
  matrix B with a smaller population, independent of I, and identical
  visible rows outside I.
* [DivCapture](CircularLaw/DivCapture.lean) proves simultaneous capture
  on any fixed subspace of dimension at most Gk. It uses a second
  independent sample, fair swaps of corresponding rows, and the bound on
  complex coordinate patterns. [DivReferencePlane](CircularLaw/DivReferencePlane.lean)
  associates such a subspace with B. The rank estimate for B at Gk
  controls the distance to it.
* [DivTransferMass](CircularLaw/DivTransferMass.lean) shows why few
  focused hits are impossible on these events. Remove their coordinates
  and a few large singular directions of the difference matrix. The
  remaining subspace contains a seeded unit vector of mass at most w⁵ in
  norm on I. Its distance to the reference subspace is at most 2w³.
  Too many large coordinates survive this projection for the sampled
  mass to be so small. [DivRichLaw](CircularLaw/DivRichLaw.lean) combines
  the deterministic contradiction with the coupling, and
  [DivPairLaw](CircularLaw/DivPairLaw.lean) bounds the probability of
  a failed pair by 1/4096.

## Closing the proof

[DivCornerLaw](CircularLaw/DivCornerLaw.lean) bounds the number of failed
pairs by its expectation and Markov's inequality. This step needs no
independence between pairs. [DivRankInduction](CircularLaw/DivRankInduction.lean)
uses the estimate at 2k for the starting prefix and Gk for each reference
matrix. The loss is paid by the threshold gap in
[DivPayments](CircularLaw/DivPayments.lean). Concentration recovers the
exponential probability bound, so the two recursive calls close.
[DivRankLaw](CircularLaw/DivRankLaw.lean) verifies the hypotheses
eventually and applies the result to the whole square.

[DenseBad](CircularLaw/DenseBad.lean) applies the induction below
the cutoff ⌈n^(2/3)⌉. At larger degrees q/n ≤ 2 n^(−1/12), so even
using the minimum bound for all q exceptional values costs o(1) on
average. The [all-density proof](DENSE_PROOF.md) then handles both the
normalization and the complement. The [preprint](../research/divergent/divergent.tex)
gives the mathematical argument and a guide to its Lean declarations.

## Sharpness

[SparseCriterion.lean](CircularLaw/SparseCriterion.lean) proves
`CircularLaw.sparse_circular_law_iff`. For every sparse sequence the
conclusion is equivalent to d → ∞. More generally, convergence forces
min(d,n−d) → ∞ for any eventually valid degree sequence.

For any integer D let r = exp(−2D)/8. If min(d,n−d) ≤ D, n ≥ 2D, and
rn ≥ 1, [DivAtomObstruction](CircularLaw/DivAtomObstruction.lean)
gives the finite estimate

    P(bounded-Lipschitz distance > r²) ≥ 4r.

Indeed, one of the two constant column types occurs with probability
at least 8r per column. Its expected count gives a probability at least
4r of at least 4rn identical columns. At most one dimension in their
span can contribute to the rank. [DivFlatColumns](CircularLaw/DivFlatColumns.lean)
bounds the algebraic multiplicity at zero from below by the resulting
nullity. [DivTentTest](CircularLaw/DivTentTest.lean) uses the function
max(r − |z|, 0) to detect this excess mass. Column independence is
unnecessary.

## The shift zero and slow examples

[VoidMoments](CircularLaw/VoidMoments.lean) proves that the empty-column
count Z has mean μ = n(1−d/n)^n and variance at most μ.
The two-column estimate uses negative correlation, even though the row
supports are dependent across columns.
[VoidBounds](CircularLaw/VoidBounds.lean) gives P(invertible) ≤ 1/μ for
μ > 0, since any empty column forces singularity.
[VoidRate](CircularLaw/VoidRate.lean) bounds μ between
exp(log n − d − 2d²/n) and exp(log n − d) when 2d ≤ n.

[ZeroColumns](CircularLaw/ZeroColumns.lean) proves the following limits.

* If log n − d → ∞, then μ ∼ n exp(−d) → ∞ and Z/μ → 1 in probability.
  If also d → ∞, the ESD converges to the circular law while singularity
  has probability tending to one. See `singular_circular_law`.
* For d → ∞ and eventually valid degrees, Z/n → 0 in probability.
* If d − log n → ∞, the probability of any empty column tends to zero.
  Other causes of singularity are outside this last assertion.

[IteratedLogExamples](CircularLaw/IteratedLogExamples.lean) specializes the
coexistence result to the ceiling of log iterated k+2 times, for every
fixed natural k. It also checks that the degree divided by any fixed
positive power of the preceding iterated logarithm tends to zero.
