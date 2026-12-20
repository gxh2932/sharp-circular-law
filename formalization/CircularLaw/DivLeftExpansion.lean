import CircularLaw.DivLeftWitness

/-!
# Uniform small-set expansion for the adjoint of a square prefix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped NNReal Matrix

theorem visible_adjoint_expansion {N M d k : ℕ} (hN : 0 < N) (hMN : M ≤ N)
    (hk : 0 < k) (hdN : d ≤ N) (a : Fin M ↪ Fin N) {β u : ℝ} (hβ : β ≤ 1)
    (hd : Real.exp 64 ≤ d) (hu : Real.exp 128 * d * u ≤ N)
    (hloss : 4 * (N - M) ≤ d * k) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬ MatrixUniqueExpansionBudget (visible a x)ᴴ (Function.Embedding.refl _) β N d k u) ≤
      2 * Real.exp (-(d : ℝ) * k / 16) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdR := large_expansion_degree_exp_lower.trans hd
  have hd' : 32 ≤ d := by exact_mod_cast (show 32 ≤ (d : ℝ) by linarith)
  let q : ℝ≥0 := ⟨Real.exp 128 * d / (2 * N), by positivity⟩
  have he (l : ℕ) : (l : ℝ) * q ≤ 1 / 2 ↔ Real.exp 128 * d * l ≤ N := by
    change (l : ℝ) * (Real.exp 128 * d / (2 * N)) ≤ 1 / 2 ↔ _
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  let V := fun (x : Fin M → RowSlice N d) (S : Finset (Fin M)) =>
    if k ≤ S.card then
      ((matrixUniqueNeighbourhood (visible a x)ᴴ (Function.Embedding.refl _) β S).card : ℝ)
    else sourceGraphExpansion N d S.card
  have hFixed : ∀ ell : ℕ, 0 < ell → (ell : ℝ) * q ≤ 1 / 2 →
      (finiteUniformMeasure (Fin M → RowSlice N d)).real {x |
        ∃ S : Finset (Fin M), S.card = ell ∧ V x S < sourceGraphExpansion N d ell} ≤
        1 * Real.exp (-(d : ℝ) * ell / 16) := by
    intro ell hell hsmall
    have hsize := (he ell).mp hsmall
    have hD : 0 < (d : ℝ) * ell := by positivity
    have hscale : 128 ≤ Real.log ((N : ℝ) / ((d : ℝ) * ell)) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hD, ← mul_assoc]
      exact hsize
    have hellN : ell ≤ N := by
      have hh : 1 ≤ Real.exp 128 * d := by
        nlinarith [Real.add_one_le_exp 128]
      exact_mod_cast (show (ell : ℝ) ≤ N by nlinarith [Nat.cast_nonneg (α := ℝ) ell])
    have hbox := box_expansion hMN id id (fun T => by simp; omega)
      (fun _ _ h => h) hN hd' hdN hell hellN hscale
    rw [one_mul, finiteUniformMeasure_real]
    refine (uniformProbability_mono ?_).trans hbox
    rintro x ⟨S, rfl, hbad⟩
    have hSk : k ≤ S.card := by
      by_contra h
      simp only [V, if_neg h, lt_self_iff_false] at hbad
    simp only [V, if_pos hSk] at hbad
    refine ⟨S, rfl, ?_⟩
    rw [Finset.image_id]
    by_contra! h
    exact hbad.not_ge (adjoint_witness_bound x a S hβ hd' hscale hell hN
      (hloss.trans (Nat.mul_le_mul_left _ hSk)) h)
  have h := small_set_cardinality_failure_to_uniform
    (finiteUniformMeasure (Fin M → RowSlice N d)) hk q hd (by norm_num : (0 : ℝ) ≤ 1) V hFixed
  rw [finiteUniformMeasure_real, mul_one] at h
  refine (uniformProbability_mono ?_).trans h
  intro x hx
  unfold MatrixUniqueExpansionBudget at hx
  push Not at hx
  obtain ⟨S, hkS, hSu, hbad⟩ := hx
  have hSk : k ≤ S.card := by exact_mod_cast hkS
  exact ⟨S, hSk, (he S.card).mpr ((mul_le_mul_of_nonneg_left hSu (by positivity)).trans hu),
    by simpa only [V, if_pos hSk] using hbad⟩

end Divergent

end CircularLaw
