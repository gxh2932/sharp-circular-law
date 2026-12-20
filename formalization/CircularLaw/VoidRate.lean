import CircularLaw.VoidBounds

/-!
# Asymptotics of the expected number of empty columns
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Void

open Divergent

variable {d : ℕ → ℕ}

theorem log_range (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, 0 < n ∧ (d n : ℝ) ≤ Real.log n ∧ 2*d n ≤ n := by
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_apply] using
      (isLittleO_log_rpow_rpow_atTop 1 (s := 1) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, h.eventually_ge_atTop 0,
    hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hu he
  have ht := (div_lt_div_iff₀ (by positivity : 0 < (n : ℝ)) (by norm_num : (0 : ℝ)<2)).mp he
  have hb : (2 : ℝ) * d n ≤ n := by linarith
  exact ⟨hn,by linarith,by exact_mod_cast hb⟩

theorem error_zero (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    Tendsto (fun n => 2*(d n : ℝ)^2 / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => (Real.log n)^2 / n) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_two, Function.comp_apply] using
      (isLittleO_log_rpow_rpow_atTop 2 (s := 1) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := hl.const_mul 2
  rw [mul_zero] at hc
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hc
  filter_upwards [log_range h] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hn.2.1 _) (by norm_num)) (by positivity)

theorem asymptotic (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    Tendsto (fun n => expected n (d n) / ((n : ℝ) * Real.exp (-(d n : ℝ)))) atTop (𝓝 1) := by
  have hl := (error_zero h).neg.rexp
  rw [neg_zero,Real.exp_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [log_range h] with n hn
    obtain ⟨hn,_,hd⟩ := hn
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (lower hn hd)
    rw [sub_eq_add_neg,Real.exp_add,sub_eq_add_neg,Real.exp_add,Real.exp_log (by positivity)]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [log_range h] with n hn
    obtain ⟨hn,_,hd⟩ := hn
    rw [div_le_one (by positivity)]
    exact (upper hn (by omega : d n ≤ n)).trans_eq (by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by positivity)])

theorem grows (h : Tendsto (fun n : ℕ => Real.log n - (d n : ℝ)) atTop atTop) :
    Tendsto (fun n => expected n (d n)) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => Real.log n - d n - 2*(d n : ℝ)^2/n) atTop atTop := by
    apply tendsto_atTop.2
    intro v
    filter_upwards [h.eventually_ge_atTop (v+1),
      (error_zero h).eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂
    linarith
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_exp_atTop.comp hl)
  filter_upwards [log_range h] with n hn
  exact lower hn.1 hn.2.2

theorem decays (hv : ∀ᶠ n in atTop, d n ≤ n)
    (h : Tendsto (fun n => (d n : ℝ) - Real.log n) atTop atTop) :
    Tendsto (fun n => expected n (d n)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h))
  · filter_upwards [hv,eventually_gt_atTop 0] with n hd hn
    have hl : 0 ≤ 1 - (d n : ℝ)/n :=
      sub_nonneg.mpr ((div_le_one (by positivity)).2 (by exact_mod_cast hd))
    unfold expected chance
    positivity
  · filter_upwards [hv,eventually_gt_atTop 0] with n hd hn
    simpa only [Function.comp_apply, neg_sub] using upper hn hd

end Void

end CircularLaw
