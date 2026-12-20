import CircularLaw.FreshRowGaussianProbability
import CircularLaw.Marginal
import CircularLaw.Binomial

/-!
# Finite resampling and a single-row hit bound

These estimates use only the finite product and marginal laws. They are
shared by the earlier degree-specific proofs and the sharp criterion.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace CircularLaw

theorem finiteMean_nested_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    finiteMean (fun a => finiteMean (f a)) = finiteMean (fun b => finiteMean (fun a => f a b)) := by
  simp only [finiteMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem uniform_probability_update_average {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (E : (ι → α) → Prop) :
    uniformProbability E = finiteMean (fun s : α =>
      uniformProbability (fun rows : ι → α => E (Function.update rows i s))) := by
  rw [← finiteMean_indicator E, finiteMean_resample_coordinate i, finiteMean_nested_comm]
  simp only [finiteMean_indicator]

theorem row_slice_hit_set_probability {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (J : Finset (Fin n)) :
    uniformProbability (fun row : RowSlice n d => ∃ p ∈ J, p ∈ row.val) ≤
      (d : ℝ) * J.card / n := by
  apply (uniformProbability_finset_exists_le J _).trans
  simp only [row_coordinate_probability hd hdn, Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end CircularLaw
