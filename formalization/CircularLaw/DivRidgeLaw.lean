import CircularLaw.DivRidgeFull
import CircularLaw.HermitizationReplacementRates

/-!
# A regularized comparison for every divergent degree
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def ridge (d : ℕ) : ℝ := Real.rpow (d : ℝ) (1 / 8)

theorem ridge_pos {d : ℕ} (hd : 0 < d) : 0 < ridge d :=
  Real.rpow_pos_of_pos (by positivity) _

theorem ridgeError_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => ridgeError (d n) (ridge (d n))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hκ : (0 : ℝ) < 1 / 8 := by norm_num
  have hLog : Tendsto (fun n => Real.log (d n : ℝ) / ridge (d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.rpow_eq_pow, ridge] using
      (isLittleO_log_rpow_atTop hκ).tendsto_div_nhds_zero.comp hc
  have hi : Tendsto (fun n => (ridge (d n))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hκ).comp hc).inv_tendsto_atTop
  have h := (hi.add hLog).const_mul 576
  simp only [add_zero, mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [hd.eventually_gt_atTop 0] with n hn
    exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (ridge_pos hn).le
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  calc
    _ ≤ 576 * rowLogDegree (d n) / ridge (d n) := by
      have h1 := rowLogDegree_ge_one hn
      have h2 := Real.sq_sqrt (show 0 ≤ rowLogDegree (d n) by linarith)
      have h3 : Real.sqrt (rowLogDegree (d n)) ≤ rowLogDegree (d n) := by nlinarith
      exact div_le_div_of_nonneg_right (by gcongr) (ridge_pos hn).le
    _ = _ := by rw [rowLogDegree_eq _ hn]; ring

def ridgeComparison (n d : ℕ) (ζ : ℂ)
    (x : RowSliceMatrix n d × BernoulliSquareSample n) : ℝ :=
  (regularizedRowPotential (fullShiftedSliceMatrix ζ x.1) (ridge d) -
    regularizedRowPotential (bernoulliSquareMatrix x.2 - ζ • 1) (ridge d)) / n

theorem ridgeComparison_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    (ζ : ℕ → ℂ) :
    VaryingConvergesInProbability (fun n => independentSquareComparisonLaw n (d n))
      (fun n => ridgeComparison n (d n) (ζ n)) 0 := by
  intro ε hε
  have he := (ridgeError_limit hd).div_const ε
  rw [zero_div] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [eventually_valid_bernoulli_degrees hd hs, eventually_gt_atTop 0] with n h hn
  have H := ridge_independent_square_prefix_probability_comparison h.1 h.2 hn (le_refl n)
    (Function.Embedding.refl (Fin n)) (ζ n) (ridge_pos h.1) hε
  simp only [ridgeComparison, sub_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact H

end Divergent

end CircularLaw
