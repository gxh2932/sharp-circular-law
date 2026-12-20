import CircularLaw.DivStage

/-!
# Uniform left and right spread at each rank in the induction
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

def stepWide {m s : ℕ} (A : Matrix (Fin s) (Fin m) ℂ)
    (C : Set ℂ) (n N k : ℕ) :=
  Wide A C (seed k) (wideSize N) (seedLevel N (seed k))
    (damp n k / Real.sqrt N) (gate n k ^ 2)

variable {n N s d k : ℕ} {z : ℂ}

theorem sample_adjoint (f : Fin s ↪ Fin N) (z : ℂ) (x : Fin s → RowSlice N d) :
    (sample f z x)ᴴ =
      diagonalEmbeddedShift (Divergent.visible f x)ᴴ (Function.Embedding.refl _) (star z) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sample, diagonalEmbeddedShift]
  simp [sample, diagonalEmbeddedShift, h,Ne.symm h]

namespace Stage

theorem adj (h : Stage n N s d k z) : Stage n N s d k (star z) :=
  { h with shift := by simpa using h.shift, shiftTop := by simpa using h.shiftTop }

theorem log_d (h : Stage n N s d k z) : Real.log (d : ℝ) ≤ 16 * logGap N (seed k) := by
  linarith only [h.degree,h.ratio,h.log_lower]

theorem damp_radius (h : Stage n N s d k z) : damp n k ≤ radius N (seed k) := by
  have h0 := (zero_le_one.trans h.frame.log_seed : 0 ≤ logGap N (seed k))
  have hp := pow_le_pow_left₀ h0 h.log_upper 5
  have hg : 0 ≤ logGap n k ^ 5 := pow_nonneg (by linarith [h.ratio]) _
  apply Real.exp_le_exp.mpr
  linarith only [h.absorb,hp,hg]

theorem delta_bound (h : Stage n N s d k z) :
    damp n k / Real.sqrt N ≤ finalRadius N d (seed k) (seedLevel N (seed k)) :=
  (div_le_div_of_nonneg_right h.damp_radius (Real.sqrt_nonneg _)).trans
    (radius_le_final h.frame h.log_d)

theorem energy_bound (h : Stage n N s d k z) :
    gate n k ^ 2 ≤ energyBudget N d (seed k) (seedLevel N (seed k)) := by
  have hh : gate n k ≤ damp n k :=
    pow_le_of_le_one (damp_pos _ _).le (damp_le _ _) (by norm_num)
  have he := pow_le_pow_left₀ (gate_pos n k).le (hh.trans h.damp_radius) 2
  exact he.trans ((le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast h.pos : (1 : ℝ) ≤ d)).trans
    (radius_energy h.frame h.log_d))

theorem spread_left (h : Stage n N s d k z) (f : Fin s ↪ Fin N) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      ¬stepWide (sample f z x)ᴴ {0} n N k) ≤ tiny := by
  have ha := seedLevel_pos h.regime.population h.seed_pos
  refine le_trans (uniformProbability_mono ?_) ((wide_left (h.adj.frame.window ha) f).trans
    ((spreadFailure_le h.seed_pos (graphSize_pos h.regime.population h.pos)).trans h.errors))
  intro x hx hw
  rw [sample_adjoint] at hx
  exact hx (hw.weaken h.delta_bound h.energy_bound)

theorem spread_right (h : Stage n N s d k z) (f : Fin (s+1) ↪ Fin N) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      ¬stepWide (diagonalEmbeddedShift (Divergent.visible f x) Fin.castSuccEmb z) Set.univ n N k) ≤ tiny := by
  have ha := seedLevel_pos h.regime.population h.seed_pos
  refine le_trans (uniformProbability_mono ?_) ((wide_right_rect (h.frame.window ha) f).trans
    ((spreadFailure_le h.seed_pos (graphSize_pos h.regime.population h.pos)).trans h.errors))
  exact fun _ hx hw => hx (hw.weaken h.delta_bound h.energy_bound)

end Stage

end Divergent

end CircularLaw
