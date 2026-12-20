import CircularLaw.DivFractions

/-!
# Admissible prefix sizes with no comparison of d to a growing lower rate
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

structure Regime (N d : ℕ) : Prop where
  population : 0 < N
  large : Real.exp 256 ≤ d
  sparse : (d : ℝ) ≤ alpha * N
  size : 1 ≤ beta * N

structure Frame (N M d k : ℕ) (z : ℂ) : Prop extends Regime N d where
  rows : M ≤ N
  hidden : ((N-M : ℕ) : ℝ) + 1 ≤ beta * N
  loss : 4 * (N-M) ≤ d*k
  seed : 0 < k
  range : (k : ℝ) ≤ beta * N
  shift : 1 ≤ ‖z‖
  shiftTop : 16 * ‖z‖ ≤ d

namespace Regime
variable {N d : ℕ}

theorem degree (h : Regime N d) : 1000000 ≤ d := by
  exact_mod_cast exp256_large.trans h.large

theorem pos (h : Regime N d) : 0 < d := by have := h.degree; omega

theorem degree_le (h : Regime N d) : 2*d ≤ N := by
  have hh : (2 : ℝ) * d ≤ N := by
    nlinarith [h.sparse, mul_le_mul_of_nonneg_right alpha_small (Nat.cast_nonneg (α := ℝ) N)]
  exact_mod_cast hh

theorem bigN (h : Regime N d) : 2 ≤ N := by
  have := h.degree
  have := h.degree_le
  omega

theorem density_sep (N : ℕ) : 1000000 * (beta * N) ≤ alpha * N := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right beta_small (Nat.cast_nonneg _)

theorem target (h : Regime N d) : 8 * wideSize N ≤ N := by
  have ht := wideSize_upper h.size
  have hh : 8 * (wideSize N : ℝ) ≤ N := by
    linarith [density_sep N, mul_le_mul_of_nonneg_right alpha_small (Nat.cast_nonneg (α := ℝ) N),
      Nat.cast_nonneg (α := ℝ) N]
  exact_mod_cast hh

theorem budget (h : Regime N d) :
    CompressionBudget N d (graphSize N d) (wideSize N) 512 := by
  have ht := wideSize_upper h.size
  have hs := graphSize_lower N h.pos
  have hb := density_sep N
  have hp := h.pos
  constructor
  · norm_num
  · apply Nat.ceil_mono
    rw [div_le_iff₀ (by positivity : 0 < (d : ℝ))]
    have hle := mul_le_mul_of_nonneg_left h.large beta_pos.le
    rw [beta_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) N)]
  · linarith [h.size]
  · change 7 * beta * N + 512 * (2 + 5*(wideSize N : ℝ)) ≤ _
    linarith [h.size]

theorem cap (_h : Regime N d) : (d : ℝ) ≤ massCap d := by
  unfold massCap
  rw [le_div_iff₀ alpha_pos]
  nlinarith [mul_le_mul_of_nonneg_right alpha_small (Nat.cast_nonneg (α := ℝ) d)]

theorem cost (h : Regime N d) {M : ℕ} (hr : M ≤ N) :
    (M : ℝ) * d ≤ ((d : ℝ) * graphSize N d / 8) * massCap d := by
  have hM : (M : ℝ) ≤ N := by exact_mod_cast hr
  apply (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)).trans
  unfold massCap
  rw [← mul_div_assoc, le_div_iff₀ alpha_pos]
  linarith [mul_le_mul_of_nonneg_right (graphSize_lower N h.pos) (Nat.cast_nonneg (α := ℝ) d)]

end Regime

namespace Frame
variable {N M d k : ℕ} {z : ℂ}

theorem near (h : Frame N M d k z) : 512 * (N-M) ≤ N := by
  have hb := Regime.density_sep N
  have ha := mul_le_mul_of_nonneg_right alpha_small (Nat.cast_nonneg (α := ℝ) N)
  exact_mod_cast (show 512 * ((N-M : ℕ) : ℝ) ≤ N by
    linarith [h.hidden, Nat.cast_nonneg (α := ℝ) N])

theorem pairLoss (h : Frame N M d k z) : 4 * (N+1) ≤ 4*M + d*graphSize N d := by
  have hnear := h.hidden
  rw [Nat.cast_sub h.rows] at hnear
  exact_mod_cast (show 4 * ((N : ℝ)+1) ≤ 4*M + (d : ℝ)*graphSize N d by
    linarith [Regime.density_sep N,graphSize_lower N h.pos,h.size])

theorem log_seed (h : Frame N M d k z) : 1 ≤ Real.log ((N : ℝ) / k) := by
  have hk := h.seed
  have hn := h.population
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
  have hs : k ≤ wideSize N := by exact_mod_cast h.range.trans (wideSize_lower N)
  have h3 : 3 * (k : ℝ) ≤ N := by exact_mod_cast (show 3*k ≤ N by have := h.target; omega)
  nlinarith [Real.exp_one_lt_three, Nat.cast_nonneg (α := ℝ) k]

end Frame

end Divergent

end CircularLaw
