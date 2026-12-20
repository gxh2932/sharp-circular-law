import CircularLaw.DivRadiusBounds

/-!
# Terminal scale for the least singular value
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {N d M : ℕ} {z : ℂ}

def terminalRadius (N : ℕ) := Real.exp (-3000000000 * Real.log (N : ℝ) ^ 5)

theorem terminal_pos (N : ℕ) : 0 < terminalRadius N := Real.exp_pos _

theorem terminal_frame (h : Regime N d) (hn : 2 ≤ beta * N)
    (hM : M ≤ N) (hM' : N ≤ M+1) (hz : 1 ≤ ‖z‖) (hz' : 16*‖z‖ ≤ d) :
    Frame N M d 1 z := by
  have hd := h.degree
  have hc : ((N-M : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show N-M ≤ 1 by omega)
  exact ⟨h, hM, by linarith, by omega, by norm_num, by simpa using h.size, hz, hz'⟩

theorem seedLevel_small (hn : 0 < N) :
    (N : ℝ) * seedLevel N 1 ^ 2 < 1 := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  unfold seedLevel
  rw [Nat.cast_one, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  field_simp
  nlinarith

theorem terminal_compatible (g : Frame N M d 1 z) :
    terminalRadius N ≤ (finalRadius N d 1 (seedLevel N 1)) ^ 2 / 2 ∧
    terminalRadius N ^ 2 ≤ energyBudget N d 1 (seedLevel N 1) := by
  have hn := g.population
  have hd := g.pos
  have hdN : d ≤ N := by have := g.degree_le; omega
  have h : 1 ≤ logGap N 1 := g.log_seed
  have h' : 1 ≤ Real.log (N : ℝ) := by simpa [logGap] using h
  have hlog : Real.log (d : ℝ) ≤ 16 * logGap N 1 := by
    simp only [logGap, Nat.cast_one, div_one]
    linarith [Real.log_le_log (by positivity : (0 : ℝ) < d)
      (by exact_mod_cast hdN : (d : ℝ) ≤ N)]
  have h5 : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 5 := le_self_pow₀ h' (by norm_num)
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg (radius_pos N 1).le (Real.sqrt_nonneg _)) (radius_le_final g hlog) 2)
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_div, le_div_iff₀ (by positivity)]
    simp only [radius, terminalRadius, logGap, Nat.cast_one, div_one]
    have heq : (N : ℝ) * 2 = Real.exp (Real.log N + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
    rw [heq, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [Real.log_two_lt_d9]
  · refine le_trans ?_ (radius_energy g hlog)
    have hle : terminalRadius N ≤ radius N 1 := by
      simp only [terminalRadius, radius, logGap, Nat.cast_one, div_one, Real.exp_le_exp]
      linarith
    exact (pow_le_pow_left₀ (terminal_pos _).le hle 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hd))

theorem terminal_probability (h : Regime N d) (hn : 2 ≤ beta * N)
    (hz : 1 ≤ ‖z‖) (hz' : 16 * ‖z‖ ≤ d) :
    uniformProbability (fun x : RowSliceMatrix N d =>
      squareSmallestSingularFailure (fullShiftedSliceMatrix z x) (terminalRadius N)) ≤
        minimumError N d (graphSize N d) beta := by
  have hright := terminal_frame h hn (Nat.sub_le N 1) (by omega) hz hz'
  have hleft := terminal_frame (M := N) (z := star z) h hn le_rfl (by omega)
    (by simpa using hz) (by simpa using hz')
  have ha := seedLevel_pos h.population (by norm_num : 0 < (1 : ℕ))
  obtain ⟨hs,he⟩ := terminal_compatible hright
  exact minimum_probability (hright.window ha) (hleft.window ha) h.degree_le
    (seedLevel_small h.population) beta_pos (wideSize_lower _) hs he

end Divergent

end CircularLaw
