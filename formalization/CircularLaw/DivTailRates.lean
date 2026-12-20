import CircularLaw.DivRankRates

/-!
# The minimum block and the probability of any failed rank estimate are negligible
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

theorem firstRank_limit : Tendsto firstRank atTop atTop := by
  suffices h : Tendsto (fun n => (firstRank n : ℝ)) atTop atTop from tendsto_natCast_atTop_iff.mp h
  apply tendsto_atTop_mono' atTop _
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (firstRank_bounds hn).1

theorem firstRank_le_bulkRank {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) :
    firstRank n ≤ bulkRank n d := by
  unfold firstRank bulkRank hermitizationDeletionCount
  apply Nat.ceil_mono
  rw [Real.rpow_eq_pow, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < d) _)]
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ) ^ (3/4 : ℝ) * (n : ℝ) ^ (1/8 : ℝ) := by gcongr
    _ ≤ n := by
      rw [← Real.rpow_add (by positivity : 0 < (n : ℝ))]
      exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4 : ℝ)+1/8 ≤ 1)).trans_eq (Real.rpow_one _)

theorem firstRank_cost_zero :
    Tendsto (fun n => (firstRank n : ℝ) * terminalCost n / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (Real.log (n : ℝ))^5 / (n : ℝ) ^ (1/4 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast_mul, Function.comp_apply, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) (s := 1/4) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := ht.const_mul 8000000000
  rw [mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall (fun n =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (terminalCost_nonneg n)) (Nat.cast_nonneg _))) _ hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) ^ (3/4 : ℝ) = n / (n : ℝ) ^ (1/4 : ℝ) := by
    rw [eq_div_iff (by positivity), ← Real.rpow_add hN]
    norm_num
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (firstRank_bounds hn).2 (terminalCost_nonneg n)) hN.le).trans_eq
  rw [he, terminalCost]
  field_simp
  ring

theorem tailCost_zero {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) :
    Tendsto (fun n => tailCost n (d n)) atTop (𝓝 0) := by
  simpa only [tailCost, Real.sqrt_zero, mul_zero, add_zero] using
    firstRank_cost_zero.add ((bulkRank_limit hd hs).sqrt.const_mul 2)

theorem rankError_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * rankError n (firstRank n)) atTop (𝓝 0) := by
  have hh := (degree_power_exponential_decay (fun n => n) tendsto_id
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/1024) 1).const_mul 2
  simp only [Real.rpow_eq_pow, Real.rpow_one, mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) (rankError_pos _ _).le) ?_ hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) * (n : ℝ) ^ (1/2 : ℝ) ≤ (firstRank n : ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (firstRank_bounds hn).1 2)
    rw [← Real.rpow_mul_natCast hN.le, show (3/4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hN, Real.rpow_one]
  have hb : -((firstRank n : ℝ)^2 / (1024 * n)) ≤ -(1/1024) * (n : ℝ) ^ (1/2 : ℝ) := by
    field_simp
    linarith
  unfold rankError
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hN.le)
    (by norm_num)

end Divergent

end CircularLaw
