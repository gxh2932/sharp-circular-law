import CircularLaw.DivTerminal
import CircularLaw.Statement

/-!
# Smallest singular value for every divergent sparse row degree
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

def spreadEnvelope (N d : ℕ) :=
  4 * Real.exp (-(d : ℝ) / 16) + (((N : ℝ)⁻¹)^3 + 2 * Real.exp (-(d : ℝ) / 32))

theorem spreadFailure_le {N d k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    spreadFailure N d k s ≤ spreadEnvelope N d := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold spreadFailure spreadEnvelope
  gcongr <;> nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem spreadEnvelope_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => spreadEnvelope n (d n)) atTop (𝓝 0) := by
  have hd' : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have he (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n => Real.exp (-(d n : ℝ) / a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hd').atBot_div_const ha)
  have hi := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).pow 3
  simpa [spreadEnvelope] using
    (((he 16 (by norm_num)).const_mul 4).add (hi.add ((he 32 (by norm_num)).const_mul 2)))

theorem eventually_frame_shift {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ‖z * (Real.sqrt (d n : ℝ) : ℂ)‖ ∧
      16 * ‖z * (Real.sqrt (d n : ℝ) : ℂ)‖ ≤ (d n : ℝ) := by
  have hCast : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hRoot := Real.tendsto_sqrt_atTop.comp hCast
  have hzPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  filter_upwards [hRoot.eventually_ge_atTop (1 / ‖z‖),
    hRoot.eventually_ge_atTop (16 * ‖z‖)] with n hLower hUpper
  simp only [Function.comp_apply] at hLower hUpper
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · have h := (div_le_iff₀ hzPos).mp hLower
    simpa only [mul_comm] using h
  · rw [← mul_assoc]
    have h := mul_le_mul_of_nonneg_right hUpper (Real.sqrt_nonneg (d n : ℝ))
    simpa only [← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)] using h

theorem eventually_regime {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) :
    ∀ᶠ n in atTop, Regime n (d n) ∧ 2 ≤ beta * n := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => (d n : ℝ)) atTop atTop := hn.comp hd
  unfold SparseDegrees at hs
  filter_upwards [eventually_gt_atTop 0, hc.eventually_ge_atTop (Real.exp 256),
    hs.eventually (gt_mem_nhds alpha_pos),
    (hn.const_mul_atTop beta_pos).eventually_ge_atTop 2] with n hn' hd' hs' hb
  exact ⟨⟨hn',hd',((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp hs').le,by linarith⟩,hb⟩

theorem minimum_error_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => minimumError n (d n) (graphSize n (d n)) beta) atTop (𝓝 0) := by
  have he : Tendsto (fun n => spreadFailure n (d n) 1 (graphSize n (d n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold spreadFailure; positivity)
      ?_ (spreadEnvelope_limit hd)
    filter_upwards [eventually_gt_atTop 0, hd.eventually_gt_atTop 0] with n hn hd'
    exact spreadFailure_le (by norm_num) (graphSize_pos hn hd')
  have hc : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have ht : Tendsto (fun n => sliceSmallBallDegreeConstant beta / Real.sqrt (d n : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hc)
  simpa [minimumError] using he.add ((ht.add he).div_const beta)

/-- The cutoff is unnormalized. Only divergence and sparsity are required. -/
theorem minimum_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : SparseDegrees d) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      squareSmallestSingularFailure
        (fullShiftedSliceMatrix (z * (Real.sqrt (d n : ℝ) : ℂ)) x)
        (Real.exp (-3000000000 * Real.log (n : ℝ) ^ 5)))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _)
    ?_ (minimum_error_limit hd)
  filter_upwards [eventually_regime hd hs, eventually_frame_shift hd hz] with n h hz'
  exact terminal_probability h.1 h.2 hz'.1 hz'.2

end Divergent

end CircularLaw
