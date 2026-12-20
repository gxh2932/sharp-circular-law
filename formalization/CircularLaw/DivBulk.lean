import CircularLaw.DivRidgeGap
import CircularLaw.SingularBottomScaling

/-!
# The truncation level and its relation to the Bernoulli logarithmic tail
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def bulk (d : ℕ) : ℝ := (ridge d)^2

theorem bulk_pos {d : ℕ} (hd : 0 < d) : 0 < bulk d := sq_pos_of_pos (ridge_pos hd)

theorem ridge_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => ridge (d n)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_natCast_atTop_atTop.comp hd)

theorem ratio_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => ridge (d n) / bulk (d n)) atTop (𝓝 0) := by
  apply (ridge_limit hd).inv_tendsto_atTop.congr'
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  simp only [bulk, Pi.inv_apply]
  field_simp [(ridge_pos hn).ne']

theorem log_bulk {d : ℕ} (hd : 0 < d) : Real.log (bulk d) = Real.log (d : ℝ) / 4 := by
  rw [bulk, ridge, Real.log_pow, Real.rpow_eq_pow, Real.log_rpow (by positivity : (0 : ℝ) < d)]
  push_cast
  ring

theorem bulk_threshold {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (T : ℝ) :
    ∀ᶠ n in atTop, Real.log (bulk (d n)) + T ≤ Real.log (Real.sqrt (d n : ℝ)) := by
  have hc : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  filter_upwards [hd.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop (4 * T)] with n hn h
  rw [log_bulk hn, Real.log_sqrt (by positivity)]
  simp only [Function.comp_apply] at h
  linarith

open scoped NNReal Matrix

theorem scaled_loss_tail {T L c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (h : Real.log L + T ≤ Real.log c) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    loss L (c * (s : ℝ)) ≤
      if T < hermitizationNegativeLog s then hermitizationNegativeLog s else 0 := by
  rw [loss, Real.log_mul hc.ne' hs.ne']
  simp only [hermitizationNegativeLog]
  split_ifs with ht
  · exact max_le (le_max_right _ _) (le_trans (by linarith : _ ≤ -Real.log (s : ℝ)) (le_max_left _ _))
  · have hh := (le_max_left _ _).trans (le_of_not_gt ht)
    exact max_le le_rfl (by linarith)

theorem bernoulli_meanLoss_le {n d : ℕ} (hd : 0 < d) (z : ℂ) (x : BernoulliSquareSample n)
    {T : ℝ} (hT : 0 ≤ T) (h : Real.log (bulk d) + T ≤ Real.log (Real.sqrt (d : ℝ)))
    (hNZ : ¬empiricalHasZero (squareSingularValuesNNReal (normalizedShiftedBernoulliMatrix d z x))) :
    meanLoss (bernoulliSquareMatrix x - (z * (Real.sqrt (d : ℝ) : ℂ)) • 1) (bulk d) ≤
      empiricalNegativeLogTail (squareSingularValuesNNReal (normalizedShiftedBernoulliMatrix d z x)) T := by
  rw [bernoulli_raw_shift_eq_sqrt_smul hd]
  have hdet := (square_singular_has_zero_iff_det_zero _).not.mp hNZ
  apply finiteMean_mono
  intro i
  rw [ordered_square_singular_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact scaled_loss_tail hT (Real.sqrt_pos.mpr (by positivity)) h
    (s := squareSingularValuesNNReal (normalizedShiftedBernoulliMatrix d z x) i)
    (square_singular_values_pos_of_det_ne_zero _ hdet i)

end Divergent

end CircularLaw
