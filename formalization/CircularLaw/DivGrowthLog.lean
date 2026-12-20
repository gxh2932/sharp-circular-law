import CircularLaw.DivFrameWindow

/-!
# Keeping the cost of amplification proportional to the fifth power of the log ratio
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def logGap (N k : ℕ) := Real.log ((N : ℝ) / k)
def radius (N k : ℕ) := Real.exp (-1000000000 * logGap N k ^ 5)
def seedLevel (N k : ℕ) := ((k : ℝ) / N) / (64 * Real.sqrt N)

variable {N d k : ℕ}

theorem seedLevel_pos (hN : 0 < N) (hk : 0 < k) : 0 < seedLevel N k := by
  unfold seedLevel
  positivity

theorem radius_pos (N k : ℕ) : 0 < radius N k := Real.exp_pos _

theorem gap_pos (h : 1 ≤ logGap N k) : 0 < logGap N k := zero_lt_one.trans_le h

theorem gap_le_fifth (h : 1 ≤ logGap N k) : logGap N k ≤ logGap N k ^ 5 :=
  le_self_pow₀ h (by norm_num)

theorem growth_steps (h : 1 ≤ logGap N k) :
    (sourceGraphIterationSteps (graphGrowthConstant (8+1)) N k : ℝ) ≤
      1638402 * logGap N k ^ 4 := by
  have he : graphGrowthConstant (8+1) = 409600 := by norm_num [graphGrowthConstant]
  unfold sourceGraphIterationSteps
  rw [he, Nat.cast_add, Nat.cast_one]
  change (⌈4 * 409600 * logGap N k ^ 4⌉₊ : ℝ) + 1 ≤ _
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * 409600 * logGap N k ^ 4),
    one_le_pow₀ h (n := 4)]

theorem growth_lower (hN : 0 < N) (hd : 0 < d) (hk : 0 < k)
    (h : 1 ≤ logGap N k) (hlog : Real.log (d : ℝ) ≤ 16 * logGap N k) :
    Real.exp (-200000000 * logGap N k ^ 5) ≤ growthFactor N d k := by
  rw [← Real.le_log_iff_exp_le (growthFactor_pos hN hd hk)]
  unfold growthFactor sourceGraphIterationRadius
  rw [one_mul, one_mul, Real.log_pow, Real.log_pow]
  have hratio : Real.log ((k : ℝ) / (d * (N : ℝ))) = -(Real.log (d : ℝ) + logGap N k) := by
    unfold logGap
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  rw [hratio]
  have hpos : 0 ≤ Real.log (d : ℝ) + logGap N k :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (gap_pos h).le
  have hmul := mul_le_mul (growth_steps h)
    (show Real.log (d : ℝ) + logGap N k ≤ 17 * logGap N k by linarith) hpos (by positivity)
  norm_num only [Nat.cast_ofNat] at hmul ⊢
  linarith [show 0 ≤ logGap N k ^ 5 from pow_nonneg (gap_pos h).le _]

theorem radius_margin (hN : 0 < N) (hd : 0 < d) (hk : 0 < k)
    (h : 1 ≤ logGap N k) (hlog : Real.log (d : ℝ) ≤ 16 * logGap N k) :
    radius N k * Real.exp (512 * logGap N k) ≤
      switchRadius N d k (seedLevel N k) * Real.sqrt N := by
  have hsqrt : 0 < Real.sqrt N := by positivity
  have hs : switchRadius N d k (seedLevel N k) * Real.sqrt N =
      Real.exp (-logGap N k) * growthFactor N d k / 4096 := by
    unfold switchRadius seedLevel logGap
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp
    ring
  rw [hs, le_div_iff₀ (by norm_num : (0 : ℝ) < 4096)]
  have hl : (4096 : ℝ) ≤ Real.exp 4096 := by linarith [Real.add_one_le_exp 4096]
  refine (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (radius_pos N k).le (Real.exp_pos _).le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (growth_lower hN hd hk h hlog)
    (Real.exp_pos _).le)
  rw [radius, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [gap_le_fifth h]

end Divergent

end CircularLaw
