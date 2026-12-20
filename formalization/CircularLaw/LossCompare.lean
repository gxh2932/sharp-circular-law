import CircularLaw.LossControl

/-!
# Comparison after scaling by a fixed normalized radius
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

theorem eventually_ridge {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ridge (d n) ≤ Real.sqrt (d n : ℝ) * r := by
  have ht : Tendsto (fun n => ridge (d n)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/8 by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp hd)
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (1/r)] with n h1 h2
  have he : Real.sqrt (d n : ℝ) = ridge (d n) ^ 4 := by
    have hh : (ridge (d n) ^ 4)^2 = (d n : ℝ) := by rw [← pow_mul]; exact ridge_eighth _
    rw [← hh, Real.sqrt_sq (by positivity)]
  rw [he]
  have h3 := (div_le_iff₀ hr).mp h2
  calc
    _ = ridge (d n) * 1 := (mul_one _).symm
    _ ≤ ridge (d n) * (ridge (d n) * r) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = ridge (d n)^2 * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) hr.le

theorem regularized_compare {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : SparseDegrees d) (ζ : ℕ → ℂ) {r : ℝ} (hr : 0 < r) :
    VaryingConvergesInProbability (fun n => independentSquareComparisonLaw n (d n))
      (fun n x => (regularizedRowPotential (fullShiftedSliceMatrix (ζ n) x.1)
        (Real.sqrt (d n : ℝ) * r) - regularizedRowPotential
        (bernoulliSquareMatrix x.2 - ζ n • 1) (Real.sqrt (d n : ℝ) * r)) / n) 0 := by
  intro ε hε
  have he := (ridgeError_limit hd).div_const ε
  rw [zero_div] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [eventually_valid_bernoulli_degrees hd hs, eventually_gt_atTop 0,
    eventually_ridge hd hr] with n h hn hη
  have H := ridge_independent_square_prefix_probability_comparison h.1 h.2 hn (le_refl n)
    (Function.Embedding.refl (Fin n)) (ζ n) ((ridge_pos h.1).trans_le hη) hε
  simp only [sub_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact H.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (ridge_pos h.1) hη) hε.le)

end LogLoss

end CircularLaw
