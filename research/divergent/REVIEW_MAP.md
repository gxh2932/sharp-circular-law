# Review map for the sharp degree criterion

This index covers the 20 labeled results in the [preprint](divergent.pdf).
The first column leads to the mathematical statement in the TeX source.
The second leads to selected Lean declarations. Line anchors refer to the
source snapshot. For the probability space, normalization and quantifier
order, start with the [direct statement review](../../formalization/SHARP_STATEMENT_REVIEW.md).

A direct check refers to a theorem in [SharpStatement.lean](../../formalization/SharpStatement.lean).
In that file the model uses ordinary Boolean matrices and explicit counts.
Other rows identify formal ingredients of the argument. Some intermediate
claims are combined or proved with different constants in the exposition.
For example, the formal induction uses a fixed small error in Lemma 8.2.
This index does not certify the natural-language exposition.

| Preprint statement | Lean declarations | What to check |
|---|---|---|
| [1.1 · Exact degree criterion](divergent.tex#L108) | [`circular_law_iff`](../../formalization/CircularLaw/SharpCriterion.lean#L66), [`circular_law_iff_both`](../../formalization/CircularLaw/SharpCriterion.lean#L71), [`sparse_circular_law_iff`](../../formalization/CircularLaw/SparseCriterion.lean#L20), [`SharpStatement.sharp`](../../formalization/SharpStatement.lean#L172) | Direct check. The library also covers boundary degrees with a totalized inverse. The preprint and the direct statement assume eventual interior degrees. |
| [1.2 · Every fixed nonzero shift](divergent.tex#L125) | [`shifted_log_determinant_limit`](../../formalization/CircularLaw/SharpCriterion.lean#L42), [`SharpStatement.shifted`](../../formalization/SharpStatement.lean#L178) | Direct check at each fixed nonzero complex shift. The deviation event includes a zero determinant. |
| [1.3 · A singular matrix with a circular limit](divergent.tex#L136) | [`singular_circular_law`](../../formalization/CircularLaw/ZeroColumns.lean#L91), [`iterated_log_singular_circular_law`](../../formalization/CircularLaw/IteratedLogExamples.lean#L69), [`SharpStatement.singular`](../../formalization/SharpStatement.lean#L195) | Direct check. The raw and normalized determinants vanish together at interior degrees. |
| [1.4 · Arbitrarily large sublinear nullity](divergent.tex#L146) | [`zero_columns_le_nullity`](../../formalization/CircularLaw/SublinearNullity.lean#L20), [`mean_bound`](../../formalization/CircularLaw/SublinearNullity.lean#L88), [`sublinear_nullity`](../../formalization/CircularLaw/SublinearNullity.lean#L102), [`SharpStatement.sublinear_nullity`](../../formalization/SharpStatement.lean#L206) | The target precedes the degree choice. The direct formulation tests the complex kernel of the unscaled matrix and uses the same degree for both limits. |
| [2.1 · A finite obstruction](obstruction.tex#L3) | [`flat_obstruction`](../../formalization/CircularLaw/DivAtomObstruction.lean#L47) | The finite obstruction uses a bounded Lipschitz test. |
| [2.2 · Empty columns](obstruction.tex#L31) | [`variance`](../../formalization/CircularLaw/VoidMoments.lean#L89), [`asymptotic`](../../formalization/CircularLaw/VoidRate.lean#L45), [`zero_column_expectation`](../../formalization/CircularLaw/ZeroColumns.lean#L16), [`many_zero_columns`](../../formalization/CircularLaw/ZeroColumns.lean#L37), [`zero_column_fraction`](../../formalization/CircularLaw/ZeroColumns.lean#L50), [`no_zero_columns_above_log`](../../formalization/CircularLaw/ZeroColumns.lean#L70) | The mean, variance, concentration and two regimes are separate results. |
| [3.1 · Singular values in raw units](reduction.tex#L25) | [`half_minimum_limit`](../../formalization/CircularLaw/DenseMinimum.lean#L83), [`base_law`](../../formalization/CircularLaw/DivBaseLaw.lean#L35), [`lower_ranks`](../../formalization/CircularLaw/DenseBad.lean#L84) | Three bounds. See the raw thresholds and the inclusive index interval in the formalization. |
| [3.2 · Mean loss](reduction.tex#L37) | [`meanLoss_bound`](../../formalization/CircularLaw/DivSumTail.lean#L51), [`tail_limit`](../../formalization/CircularLaw/DenseLoss.lean#L21), [`gap_limit`](../../formalization/CircularLaw/DenseLoss.lean#L47) | The finite estimate and its high-probability use are separate. The preprint simplifies the bound for the larger degrees. |
| [4.1 · Incidences and witnesses](geometry.tex#L31) | [`visible_degree_failure`](../../formalization/CircularLaw/DivVolume.lean#L109), [`visible_uniform_expansion`](../../formalization/CircularLaw/DivRightExpansion.lean#L16), [`visible_adjoint_expansion`](../../formalization/CircularLaw/DivLeftExpansion.lean#L17) | The formal proof separates the two witness directions and incidence budgets. |
| [4.2 · Growth to m coordinates](geometry.tex#L99) | [`grow`](../../formalization/CircularLaw/DivGrowth.lean#L59), [`growth_lower`](../../formalization/CircularLaw/DivGrowthLog.lean#L42), [`radius_energy`](../../formalization/CircularLaw/DivRadiusBounds.lean#L58) | The deterministic growth statement and the logarithmic estimates are separate. |
| [5.1 · Uniform spread](spread.tex#L8) | [`wide_right_rect`](../../formalization/CircularLaw/DivRightSpread.lean#L33), [`wide_right_square`](../../formalization/CircularLaw/DivRightSpread.lean#L17), [`wide_left`](../../formalization/CircularLaw/DivWideProbability.lean#L69), [`Band.right`](../../formalization/CircularLaw/DenseSpread.lean#L65), [`Band.left`](../../formalization/CircularLaw/DenseSpread.lean#L84) | Check the parameter windows before specializing the spread events. |
| [5.2 · Scalar tests](spread.tex#L138) | [`row_slice_scalar_small_ball_explicit`](../../formalization/CircularLaw/RowSliceScalarSmallBall.lean#L58), [`unequal_ball`](../../formalization/CircularLaw/DivUnequalBall.lean#L31) | Alternative proof in the preprint. For unequal probabilities the formal argument uses a fixed mass threshold and the corresponding small error. |
| [6.1 · One-row estimates](rank.tex#L9) | [`regularizedDistance_square_variance_le`](../../formalization/CircularLaw/RegularizedDistanceFourthMoment.lean#L89), [`regularizedDistance_slice_mean_tail`](../../formalization/CircularLaw/RegularizedDistanceConcentration.lean#L46), [`regularizedDistance_slice_absolute_moment`](../../formalization/CircularLaw/DistanceLogDegreeMoment.lean#L84), [`log_rms`](../../formalization/CircularLaw/DenseMoment.lean#L56) | One-row estimates are assembled from these inputs. The write-up includes elementary derivations of some bounds. |
| [6.2 · Base of the induction](rank.tex#L73) | [`eventually_base`](../../formalization/CircularLaw/DivBaseLaw.lean#L17), [`base_law`](../../formalization/CircularLaw/DivBaseLaw.lean#L35), [`amplify`](../../formalization/CircularLaw/DivRankConcentration.lean#L46) | The finite proof uses a readiness condition proved for all large degrees. Its amplification estimate is sufficient with the stated error. |
| [6.3 · One insertion](rank.tex#L164) | [`deficit_insert`](../../formalization/CircularLaw/DivIncrement.lean#L25), [`row_increment`](../../formalization/CircularLaw/DivIncrement.lean#L69), [`col_increment`](../../formalization/CircularLaw/DivIncrement.lean#L78) | Separate row and column versions. The singular-value array in Lean starts at zero. |
| [6.4 · Deterministic growth](rank.tex#L192) | [`deterministic`](../../formalization/CircularLaw/DivDeterministic.lean#L37) | Combines the two insertions and the allowed number of failed pairs. |
| [8.1 · Reference square](induction.tex#L39) | [`swapAtMiss_twice`](../../formalization/CircularLaw/DivSwapReference.lean#L20), [`swapAtMiss_hit`](../../formalization/CircularLaw/DivSwapReference.lean#L27), [`compare_reference`](../../formalization/CircularLaw/DivSwapReference.lean#L56) | The construction is used as a finite product permutation and a probability comparison. |
| [8.2 · Simultaneous sampling](induction.tex#L64) | [`DrawReady.capture`](../../formalization/CircularLaw/DivCapture.lean#L21) | [CaptureAudit](../../formalization/CaptureAudit.lean) checks a vanishing bound separately. The formal induction uses the finite bound of four times 10⁻⁹, which suffices for the pair estimate. |
| [8.3 · Mass on the tested labels](induction.tex#L134) | [`rich_of_reference`](../../formalization/CircularLaw/DivTransferMass.lean#L54), [`mass_law`](../../formalization/CircularLaw/DivRichLaw.lean#L64), [`Stage.pair_law`](../../formalization/CircularLaw/DivPairLaw.lean#L47), [`ranks`](../../formalization/CircularLaw/DivRankInduction.lean#L48) | Transfer to the original square, followed by the unconditional failure estimate for each pair and the decreasing rank induction. |
| [10.1 · Aggregate loss](loss.tex#L17) | [`uniform_regularization_loss`](../../formalization/CircularLaw/RegularizationLaw.lean#L15), [`regularization_loss_iff`](../../formalization/CircularLaw/LossCriterion.lean#L18), [`singular_log_uniform_integrability`](../../formalization/CircularLaw/LossCriterion.lean#L35), [`SharpStatement.aggregate`](../../formalization/SharpStatement.lean#L226), [`SharpStatement.sparse_loss_iff`](../../formalization/SharpStatement.lean#L251), [`SharpStatement.absolute`](../../formalization/SharpStatement.lean#L267) | See the six direct checks for both normalizations below. |

## Reading the dependencies

Section 7 uses new-row and new-column estimates in
[DivFreshRow](../../formalization/CircularLaw/DivFreshRow.lean) and
[DivColumnProbe](../../formalization/CircularLaw/DivColumnProbe.lean).
The formal row estimate uses a basis, while the preprint averages over
random signs. Section 9 draws the sparse Bernoulli inputs and the
hermitization criterion from the earlier formalization. The
[all-density guide](../../formalization/DENSE_PROOF.md) traces these inputs
and the proof of the transfer by changing the degree and taking complements.



## Theorem 10.1 in the counting model

| Conclusion | Variance normalization | Sparse degree normalization |
|---|---|---|
| Simultaneous interval | [`SharpStatement.aggregate`](../../formalization/SharpStatement.lean#L226) | [`SharpStatement.sparse_aggregate`](../../formalization/SharpStatement.lean#L287) |
| Vanishing loss iff the radius vanishes | [`SharpStatement.variance_loss_iff`](../../formalization/SharpStatement.lean#L301) | [`SharpStatement.sparse_loss_iff`](../../formalization/SharpStatement.lean#L251) |
| Absolute logarithmic tail | [`SharpStatement.absolute`](../../formalization/SharpStatement.lean#L267) | [`SharpStatement.sparse_absolute`](../../formalization/SharpStatement.lean#L313) |

[BernoulliAudit](../../formalization/BernoulliAudit.lean) verifies the fixed-cutoff input
to Sections 9 and 10. [PlainModel](../../formalization/PlainModel.lean) gives all 13 direct
statements, including the two counting results, using mathlib alone.
