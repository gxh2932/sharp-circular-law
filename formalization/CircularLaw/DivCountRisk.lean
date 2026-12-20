import CircularLaw.DivDistance

/-!
# Markov bounds for the number of failed tests with arbitrary dependence
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

theorem count_risk {α ι : Type*} [Fintype α]
    (S : Finset ι) (E : ι → α → Prop) (F : α → Prop) {p q : ℝ} {r : ℕ}
    (hr : 0 < r) (hE : ∀ i ∈ S, uniformProbability (E i) ≤ p)
    (hF : ∀ x, F x → r ≤ ∑ i ∈ S, if E i x then 1 else 0)
    (h : (S.card : ℝ) * p ≤ q * r) : uniformProbability F ≤ q := by
  let f := fun x => ∑ i ∈ S, if E i x then (1 : ℝ) else 0
  have ht (x : α) (hx : F x) : (r : ℝ) ≤ f x := by
    have he := Nat.cast_le (α := ℝ) |>.mpr (hF x hx)
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, f] using he
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine (finite_uniform_markov F f hr' (fun x => Finset.sum_nonneg
    fun i _ => by split <;> norm_num) ht).trans ((div_le_iff₀ hr').mpr ?_)
  rw [show f = _ from rfl, finiteMean_finset_sum S (fun i x => if E i x then (1 : ℝ) else 0)]
  simp only [finiteMean_indicator]
  exact (Finset.sum_le_sum hE).trans (by simpa using h)

end Divergent

end CircularLaw
