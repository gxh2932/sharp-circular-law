import CircularLaw.DivLeaveOne

/-!
# From both spread assertions to small singular values
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

theorem many_bad_probability {Ω : Type*} [Fintype Ω] {N : ℕ}
    (E : Fin N → Ω → Prop) {p q : ℝ} (hp : 0 < p) (hN : 0 < N)
    (hq : ∀ i, uniformProbability (E i) ≤ q) :
    uniformProbability (fun x => p * N ≤
      (((Finset.univ.filter (fun i => E i x)).card : ℝ))) ≤ q / p := by
  let f := fun x => (((Finset.univ.filter (fun i => E i x)).card : ℝ))
  have hm : finiteMean f ≤ (N : ℝ) * q := by
    have heq : f = fun x => ∑ i, if E i x then (1 : ℝ) else 0 := by
      funext x
      simp only [f, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq, finiteMean_finset_sum _ (fun i x => if E i x then (1 : ℝ) else 0)]
    simp_rw [finiteMean_indicator]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)).trans_eq (by simp)
  apply (finite_uniform_markov _ f (by positivity : 0 < p * (N : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ hx => hx)).trans
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans_eq (by field_simp)

theorem wide_adjoint_many_close {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {a δ b τ ε : ℝ} {t : ℕ} (hseed : (N : ℝ) * a ^ 2 < 1)
    (hδ : 0 < δ) (hτε : τ ≤ ε * δ) (hτ : τ ^ 2 ≤ b)
    (h : Wide Aᴴ {0} 1 t a δ b) (hsmall : squareSmallestSingularFailure A τ) :
    t ≤ (sourceCloseRowDistances (complexConjugateRows A) ε).card := by
  obtain ⟨j, hj⟩ := hsmall
  obtain ⟨x,hx,himage⟩ := square_singular_value_has_unit_adjoint_witness A j
  have hnorm := himage.le.trans hj
  have hw := h x (unit_seed x hx hseed)
    ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hτ) 0 (Set.mem_singleton _)
  rw [deviations_zero] at hw
  apply hw.trans
  apply Finset.card_le_card
  intro i hi
  have hxi : δ ≤ ‖x i‖ := (Finset.mem_filter.mp hi).2
  have hdist := finite_row_coefficient_distance_bound (complexConjugateRows A) (fun j => x j) i
  rw [finite_conjugate_row_combination_eq_adjoint] at hdist
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hnorm.trans hτε)) hδ
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  apply le_of_mul_le_mul_left _ (hδ.trans_le hxi)
  exact (hdist.trans (hnorm.trans hτε)).trans
    ((mul_le_mul_of_nonneg_left hxi he).trans_eq (mul_comm _ _))

theorem full_adjoint_shift {N d : ℕ} (x : RowSliceMatrix N d) (z : ℂ) :
    (fullShiftedSliceMatrix z x)ᴴ =
      diagonalEmbeddedShift (visible (Function.Embedding.refl _) x)ᴴ
        (Function.Embedding.refl _) (star z) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [fullShiftedSliceMatrix, sliceMatrix, visible, diagonalEmbeddedShift]
  simp [fullShiftedSliceMatrix, sliceMatrix, visible, diagonalEmbeddedShift,
    h, Ne.symm h]

end Divergent

end CircularLaw
