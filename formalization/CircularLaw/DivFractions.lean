import CircularLaw.DivMinimumWindow

/-!
# Absolute fractions for the two stages of spread
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- The graph iteration stops at a fraction alpha/d. The target is the
smaller fixed fraction beta, independent of n, d and the shift. -/
def alpha : ℝ := Real.exp (-256)
def beta : ℝ := Real.exp (-512)

theorem alpha_pos : 0 < alpha := Real.exp_pos _
theorem beta_pos : 0 < beta := Real.exp_pos _

theorem alpha_mul : alpha * Real.exp 256 = 1 := by
  rw [alpha, ← Real.exp_add]; norm_num

theorem beta_mul : beta * Real.exp 256 = alpha := by
  rw [beta, alpha, ← Real.exp_add]; norm_num

theorem exp256_large : (1000000 : ℝ) ≤ Real.exp 256 := by
  have h : 65536 ≤ Real.exp 128 :=
    large_expansion_degree_exp_lower.trans (Real.exp_le_exp.mpr (by norm_num))
  rw [show (256 : ℝ) = 128 + 128 by norm_num, Real.exp_add]
  nlinarith

theorem alpha_small : 1000000 * alpha ≤ 1 := by
  rw [← alpha_mul, mul_comm 1000000]
  exact mul_le_mul_of_nonneg_left exp256_large alpha_pos.le

theorem beta_small : 1000000 * beta ≤ alpha := by
  rw [← beta_mul, mul_comm 1000000]
  exact mul_le_mul_of_nonneg_left exp256_large beta_pos.le

theorem beta_le_one : beta ≤ 1 := by linarith [alpha_small, beta_small, beta_pos]

theorem alpha_exp128 : 2 * alpha * Real.exp 128 ≤ 1 := by
  rw [mul_assoc, alpha, ← Real.exp_add]
  norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp 128]

def graphSize (N d : ℕ) := ⌈alpha * N / d⌉₊

def wideSize (N : ℕ) := ⌈beta * N⌉₊

def massCap (d : ℕ) := 8 * (d : ℝ) / alpha

variable {N d : ℕ}

theorem graphSize_pos (hN : 0 < N) (hd : 0 < d) : 0 < graphSize N d :=
  Nat.ceil_pos.mpr (div_pos (mul_pos alpha_pos (by positivity)) (by positivity))

theorem wideSize_lower (N : ℕ) : beta * N ≤ wideSize N := Nat.le_ceil _

theorem wideSize_upper (hn : 1 ≤ beta * N) : (wideSize N : ℝ) ≤ 2 * beta * N := by
  have h : (wideSize N : ℝ) < beta * N + 1 := Nat.ceil_lt_add_one
    (mul_nonneg beta_pos.le (Nat.cast_nonneg N))
  linarith

theorem graphSize_lower (N : ℕ) (hd : 0 < d) : alpha * N ≤ (d : ℝ) * graphSize N d := by
  rw [mul_comm (d : ℝ), ← div_le_iff₀ (by positivity : (0 : ℝ) < d)]
  exact Nat.le_ceil _

theorem graphSize_upper (hd : 0 < d) (hs : (d : ℝ) ≤ alpha * N) :
    (d : ℝ) * graphSize N d ≤ 2 * alpha * N := by
  have h := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg alpha_pos.le (Nat.cast_nonneg N))
    (Nat.cast_nonneg (α := ℝ) d))
  have h' := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) d)
  rw [add_mul, div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)] at h'
  unfold graphSize
  linarith

theorem graphSize_cap (hd : 0 < d) (hs : (d : ℝ) ≤ alpha * N) :
    Real.exp 128 * (d : ℝ) * graphSize N d ≤ N := by
  have h := mul_le_mul_of_nonneg_left (graphSize_upper hd hs) (Real.exp_pos 128).le
  linarith [mul_le_mul_of_nonneg_right alpha_exp128 (Nat.cast_nonneg (α := ℝ) N)]

theorem graphSize_log (hN : 0 < N) (hd : 65536 ≤ (d : ℝ)) :
    Real.log ((N : ℝ) / graphSize N d) ≤ d := by
  have hd' : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  have hpos : 0 < (graphSize N d : ℝ) := by exact_mod_cast graphSize_pos hN hd'
  have hratio : (N : ℝ) / graphSize N d ≤ Real.exp 256 * d := by
    apply (div_le_iff₀ hpos).mpr
    have h := mul_le_mul_of_nonneg_left (graphSize_lower N hd') (Real.exp_pos 256).le
    linarith [congrArg (fun x : ℝ => x * N) alpha_mul]
  apply (Real.log_le_log (by positivity) hratio).trans
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  linarith [small_set_expansion_log_degree_bound hd, Real.log_le_log
    (by positivity : 0 < (d : ℝ)) (show (d : ℝ) ≤ d+1 by linarith)]

end Divergent

end CircularLaw
