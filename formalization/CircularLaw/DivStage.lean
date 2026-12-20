import CircularLaw.DivPayments

/-!
# Prefix geometry for an intermediate-rank step
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def tiny : ℝ := 1 / 1000000000

theorem tiny_pos : 0 < tiny := by unfold tiny; norm_num

structure Stage (n N s d k : ℕ) (z : ℂ) : Prop extends Scale n d k where
  regime : Regime N d
  enough : 1000000000000 ≤ d
  sparse : 1024 * d ≤ k
  small : 100 * (k : ℝ) ≤ beta * N
  population : N ≤ n
  half : n ≤ 2*s
  visible : n-s ≤ 12*k
  hidden : s + reserve k ≤ N
  shift : 1 ≤ ‖z‖
  shiftTop : 16 * ‖z‖ ≤ d
  errors : spreadEnvelope N d ≤ tiny

namespace Stage
variable {n N s d k : ℕ} {z : ℂ}

theorem rows (h : Stage n N s d k z) : s ≤ N := by have := h.hidden; omega
theorem row_pos (h : Stage n N s d k z) : 0 < s := by
  have := h.toScale.ambient
  have := h.half
  omega

theorem seed_low (h : Stage n N s d k z) : k ≤ 2000000 * seed k := by
  have := h.large
  unfold seed
  omega

theorem seed_pos (h : Stage n N s d k z) : 0 < seed k := by
  have := h.seed_low
  have := h.large
  omega

theorem frame (h : Stage n N s d k z) : Frame N s d (seed k) z := by
  have hK := h.large
  have hks := h.visible
  have hNs := h.population
  have h1 : N-s ≤ 12*k := by omega
  have h2 : ((N-s : ℕ) : ℝ) ≤ 12*k := by exact_mod_cast h1
  have h3 : (2000000 : ℝ) ≤ k := by exact_mod_cast hK
  refine ⟨h.regime, h.rows, by linarith only [h2, h3, h.small], ?_, h.seed_pos, ?_, h.shift, h.shiftTop⟩
  · have hd := Nat.mul_le_mul_right (seed k) h.enough
    have := h.seed_low
    omega
  · have hle : (seed k : ℝ) ≤ k := Nat.cast_le.mpr (Nat.div_le_self _ _)
    linarith only [h3,hle,h.small]

theorem log_lower (h : Stage n N s d k z) : logGap n k ≤ logGap N (seed k) := by
  have hn := h.toScale.ambient
  have hk := h.toScale.rank_pos
  have hs := h.seed_pos
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show n * seed k ≤ N * k from calc
    _ ≤ (2*N) * seed k := Nat.mul_le_mul_right _ (by have := h.half; have := h.rows; omega)
    _ = N * (2*seed k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold seed; omega))

theorem log_upper (h : Stage n N s d k z) : logGap N (seed k) ≤ 2 * logGap n k := by
  have hn := h.toScale.ambient
  have hk := h.toScale.rank_pos
  have hs := h.seed_pos
  have hN := h.regime.population
  have he : Real.log (2000000 : ℝ) ≤ 32 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have hE : (2 : ℝ)^32 ≤ Real.exp 32 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) 32
        |>.trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact le_trans (by norm_num) hE
  have hh : (N : ℝ) / seed k ≤ 2000000 * ((n : ℝ) / k) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show N*k ≤ (2000000*n)*seed k from calc
      _ ≤ n * (2000000*seed k) := Nat.mul_le_mul h.population h.seed_low
      _ = _ := by ring)
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  unfold logGap
  linarith only [he,hlog,show (32 : ℝ) ≤ Real.log ((n : ℝ) / k) from h.ratio]

end Stage

end Divergent

end CircularLaw
