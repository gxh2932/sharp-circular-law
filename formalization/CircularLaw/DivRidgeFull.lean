import CircularLaw.DivRidgeIncrement
import CircularLaw.ShiftedSquarePrefixComparison

/-!
# Comparing all rows at positive ridge with degree-only error
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw.Divergent

set_option maxHeartbeats 600000

theorem ridge_rowHybrid_coordinate_integral_le {m n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hkn : m + 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (u : Fin (m + 1) → EuclideanSpace ℂ (Fin n))
    (i : Fin (m + 1))
    (rest : Fin m → ReplacementRowPair n d) :
    (∫ pair, |regularizedRowPotential (rowHybridMatrix u (i.val + 1) (i.insertNth pair rest)) η -
      regularizedRowPotential (rowHybridMatrix u i.val (i.insertNth pair rest)) η|
      ∂replacementRowPairLaw (by omega) hdn) ≤
      ridgeError d η := by
  simp_rw [rowHybrid_potential_increment]
  simp_rw [regularizedRowPotential_hybrid_increment (hybridOtherRows u i rest) hη (u i)]
  exact one_row_ridge_comparison hd hdn
    (hybridConjugateComparisonMatrix_positive_contraction (hybridOtherRows u i rest) hη) η hη
    (u i) (replacementRowPairLaw (by omega) hdn)
    Prod.fst measurable_fst (replacementRowPairLaw_slice_marginal _ _)
    Prod.snd measurable_snd (replacementRowPairLaw_bernoulli_marginal _ _)

theorem ridge_rowHybrid_expected_increment_le {m n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hkn : m + 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (u : Fin (m + 1) → EuclideanSpace ℂ (Fin n))
    (i : Fin (m + 1)) :
    (∫ rows, |regularizedRowPotential (rowHybridMatrix u (i.val + 1) rows) η -
      regularizedRowPotential (rowHybridMatrix u i.val rows) η|
      ∂Measure.pi (fun _ : Fin (m + 1) => replacementRowPairLaw (by omega) hdn)) ≤
      ridgeError d η := by
  apply finite_product_integral_le_of_coordinate_bound
  exact ridge_rowHybrid_coordinate_integral_le hd hdn hkn hη u i

theorem ridge_row_replacement_finite_product_succ {m n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hkn : m + 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (u : Fin (m + 1) → EuclideanSpace ℂ (Fin n))
    :
    (1 / (n : ℝ)) *
      (∫ rows, |regularizedRowPotential (rowHybridMatrix u (m + 1) rows) η -
        regularizedRowPotential (rowHybridMatrix u 0 rows) η|
        ∂Measure.pi (fun _ : Fin (m + 1) => replacementRowPairLaw (by omega) hdn)) ≤
      ridgeError d η := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hTel := finite_expected_telescope
    (Measure.pi (fun _ : Fin (m + 1) => replacementRowPairLaw (by omega) hdn))
    (fun t rows => regularizedRowPotential (rowHybridMatrix u t rows) η) (m + 1)
    (ridgeError d η)
    (fun i hi => ridge_rowHybrid_expected_increment_le hd hdn hkn hη u ⟨i, hi⟩)
  have hB : 0 ≤ ridgeError d η := by unfold ridgeError; positivity
  have hRatio : ((m + 1 : ℕ) : ℝ) / n ≤ 1 :=
    (div_le_one hn).mpr (by exact_mod_cast hkn)
  calc
    _ ≤ (1 / (n : ℝ)) * (((m + 1 : ℕ) : ℝ) *
        ridgeError d η) :=
      mul_le_mul_of_nonneg_left hTel (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) / n) *
        ridgeError d η := by ring
    _ ≤ 1 * ridgeError d η :=
      mul_le_mul_of_nonneg_right hRatio hB
    _ = _ := one_mul _

theorem ridge_row_replacement_finite_product {n d k : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) {η : ℝ} (hη : 0 < η)
    (u : Fin k → EuclideanSpace ℂ (Fin n))
    :
    (1 / (n : ℝ)) *
      (∫ rows, |regularizedRowPotential (rowHybridMatrix u k rows) η -
        regularizedRowPotential (rowHybridMatrix u 0 rows) η|
        ∂Measure.pi (fun _ : Fin k => replacementRowPairLaw (by omega) hdn)) ≤
      ridgeError d η := by
  cases k with
  | zero => omega
  | succ m => exact ridge_row_replacement_finite_product_succ hd hdn hkn hη u

theorem ridge_row_replacement_finite_probability_bound {n d k : ℕ}
    (hd : 0 < d) (hdn : d ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {η : ℝ} (hη : 0 < η) (u : Fin k → EuclideanSpace ℂ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin k => replacementRowPairLaw (show 0 < n by omega) hdn)).real
      {rows | ε < |regularizedRowPotential (rowHybridMatrix u k rows) η -
        regularizedRowPotential (rowHybridMatrix u 0 rows) η| / n} ≤
      ridgeError d η / ε := by
  let μ := Measure.pi (fun _ : Fin k => replacementRowPairLaw (show 0 < n by omega) hdn)
  let f := fun rows : Fin k → ReplacementRowPair n d => (regularizedRowPotential (rowHybridMatrix u k rows) η -
    regularizedRowPotential (rowHybridMatrix u 0 rows) η) / n
  have hnReal : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpected := ridge_row_replacement_finite_product hd hdn hk hkn hη u
  have hMark := mean_absolute_deviation_probability_bound μ f 0 Integrable.of_finite hε
  have hIntegral : (∫ rows, |f rows - 0| ∂μ) =
      (1 / (n : ℝ)) * (∫ rows, |regularizedRowPotential (rowHybridMatrix u k rows) η -
        regularizedRowPotential (rowHybridMatrix u 0 rows) η| ∂μ) := by
    simp only [f, sub_zero, abs_div, abs_of_nonneg hnReal, integral_div]
    ring
  rw [hIntegral] at hMark
  simp only [f, sub_zero, abs_div, abs_of_nonneg hnReal] at hMark
  exact hMark.trans (div_le_div_of_nonneg_right hExpected hε.le)

theorem ridge_independent_square_prefix_probability_comparison {k n d : ℕ}
    (hd : 0 < d) (hdn : d ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (f : Fin k ↪ Fin n) (ζ : ℂ) {η : ℝ} (hη : 0 < η)
    {ε : ℝ} (hε : 0 < ε) :
    (independentSquareComparisonLaw n d).real
      {samples | ε < |regularizedRowPotential
        (matrixRowRestriction (fullShiftedSliceMatrix ζ samples.1) f) η -
        regularizedRowPotential
          (matrixRowRestriction (bernoulliSquareMatrix samples.2 - ζ • 1) f) η| / n} ≤
      ridgeError d η / ε := by
  have hLaw := independent_square_prefix_pairs_law (show 0 < n by omega) hdn f
  have hEvent := finite_law_event_real (measurable_of_countable (squareComparisonPrefixPairs f)) hLaw
    (fun rows => ε < |regularizedRowPotential (rowHybridMatrix (squareComparisonRowShift f ζ) k rows) η -
      regularizedRowPotential (rowHybridMatrix (squareComparisonRowShift f ζ) 0 rows) η| / n)
  simp only [square_prefix_hybrid_full, square_prefix_hybrid_zero] at hEvent
  rw [hEvent]
  have hBound := ridge_row_replacement_finite_probability_bound hd hdn hk hkn hη
    (squareComparisonRowShift f ζ) hε
  exact hBound

end CircularLaw.Divergent
