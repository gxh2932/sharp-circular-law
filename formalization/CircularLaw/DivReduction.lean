import CircularLaw.DivMeanLoss
import CircularLaw.DivMinimumLaw
import CircularLaw.SliceMinimumDeterminantComparison
import CircularLaw.RowSliceCircularFromLogLimit
import CircularLaw.RowSliceNormalizedLogComparison

/-!
# Reducing sparse circular convergence to the slice logarithmic deficit
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix
set_option maxHeartbeats 800000

def SliceTail (d : ℕ → ℕ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
    ε < meanLoss (fullShiftedSliceMatrix (z * (Real.sqrt (d n : ℝ) : ℂ)) x)
      (bulk (d n)))) atTop (𝓝 0)

theorem paired_zeros {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => (independentSquareComparisonLaw n (d n)).real
      (independentSquareDeterminantZero n (d n) z)) atTop (𝓝 0) := by
  apply independent_square_det_zero_probability_of_slice_minimum d hd hs z hz terminalRadius
    (Eventually.of_forall terminal_pos)
  simpa only [rowSliceMatrixLaw, finiteUniformMeasure_real, terminalRadius] using minimum_limit hd hs hz

theorem paired_loss {d : ℕ → ℕ} {z : ℂ} (h : SliceTail d z) :
    VaryingConvergesInProbability (fun n => independentSquareComparisonLaw n (d n))
      (fun n x => meanLoss (fullShiftedSliceMatrix (z * (Real.sqrt (d n : ℝ) : ℂ)) x.1)
        (bulk (d n))) 0 := by
  intro ε hε
  apply (h ε hε).congr'
  filter_upwards with n
  have h0 : ∀ A : Matrix (Fin n) (Fin n) ℂ, 0 ≤ meanLoss A (bulk (d n)) :=
    fun _ => finiteMean_nonneg fun _ => loss_nonneg _ _
  simp only [sub_zero, abs_of_nonneg (h0 _)]
  exact ((independent_square_slice_event_real n (d n) (fun x =>
    ε < meanLoss (fullShiftedSliceMatrix (z * (Real.sqrt (d n : ℝ) : ℂ)) x)
      (bulk (d n)))).trans (finiteUniformMeasure_real _)).symm

theorem ridge_algebra (a b x y n : ℝ) :
    (x - y) / n = (a - b) / n - ((a - x) / n - (b - y) / n) := by ring

theorem raw_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    {z : ℂ} (hz : z ≠ 0) (h : SliceTail d z) :
    VaryingConvergesInProbability (fun n => independentSquareComparisonLaw n (d n))
      (fun n => independentSquareLogDeterminantDifference n (d n) z) 0 := by
  let μ := fun n => independentSquareComparisonLaw n (d n)
  let ζ := fun n => z * (Real.sqrt (d n : ℝ) : ℂ)
  let A := fun n (s : RowSliceMatrix n (d n) × BernoulliSquareSample n) =>
    fullShiftedSliceMatrix (ζ n) s.1
  let B := fun n (s : RowSliceMatrix n (d n) × BernoulliSquareSample n) =>
    bernoulliSquareMatrix s.2 - ζ n • 1
  have hZ := paired_zeros hd hs hz
  have hZA : Tendsto (fun n => (μ n).real {s | (A n s).det = 0}) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono (fun _ h0 => Or.inl h0)) hZ
  have hZB : Tendsto (fun n => (μ n).real {s | (B n s).det = 0}) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => measureReal_mono (fun _ h0 => Or.inr h0)) hZ
  have ha := gap_limit μ A hd hZA (paired_loss h)
  have hb := gap_limit μ B hd hZB
    (varying_bernoulli_probability_on_independent_coupling d hd hs (fun n x => meanLoss
      (bernoulliSquareMatrix x - ζ n • 1) (bulk (d n))) 0 (bernoulli_meanLoss_limit hd hs hz))
  have ht := varying_probability_sub μ (ridgeComparison_limit hd hs ζ)
    (varying_probability_sub μ ha hb)
  simp only [sub_zero] at ht
  have eq : (fun n => independentSquareLogDeterminantDifference n (d n) z) =
      (fun n x => ridgeComparison n (d n) (ζ n) x -
        (gap (A n x) (ridge (d n)) - gap (B n x) (ridge (d n)))) := by
    funext n x
    exact ridge_algebra (regularizedRowPotential (A n x) (ridge (d n)))
      (regularizedRowPotential (B n x) (ridge (d n))) (Real.log ‖(A n x).det‖)
      (Real.log ‖(B n x).det‖) n
  rw [eq]
  exact ht

theorem circular_of_tail (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    (h : ∀ z : ℂ, z ≠ 0 → SliceTail d z) : CircularConvergence d := by
  apply row_slice_variance_circular_convergence_of_log_limit d hd hs
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  apply row_slice_log_determinant_converges_of_independent_comparison d hd hs z hz
  exact independent_normalized_log_det_comparison_of_raw_and_zero_probability d hd hs z
    (paired_zeros hd hs hz) (raw_limit hd hs hz (h z hz))

end Divergent

end CircularLaw
