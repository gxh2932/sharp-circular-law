import CircularLaw.DivPatterns

/-!
# Weighted counting bounds for exceptions and sign patterns
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- The parameter L may be chosen after the desired exponential margin is fixed. -/
theorem sparse_family_bound {ι : Type*} (S : Finset ι) (F : Finset (Finset ι)) {L r : ℝ}
    (hL : 0 ≤ L) (h : ∀ T ∈ F, T ⊆ S ∧ (T.card : ℝ) ≤ r) :
    (F.card : ℝ) ≤ Real.exp (Real.exp (-L) * S.card + L * r) := by
  let q := Real.exp (-L)
  have hsub : F ⊆ S.powerset := fun T hT => Finset.mem_powerset.mpr (h T hT).1
  have hpow : (F.card : ℝ) * Real.exp (-(L*r)) ≤ Real.exp (q * S.card) := by
    calc
      _ = ∑ _T ∈ F, Real.exp (-(L*r)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ F, q ^ T.card := by
        apply Finset.sum_le_sum
        intro T hT
        dsimp only [q]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        nlinarith [(h T hT).2]
      _ ≤ ∑ T ∈ S.powerset, q ^ T.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
      _ = (q + 1) ^ S.card := by
        simpa only [one_pow, mul_one] using Finset.sum_pow_mul_eq_add_pow q 1 S
      _ ≤ (Real.exp q) ^ S.card := pow_le_pow_left₀
        (add_nonneg (Real.exp_pos _).le zero_le_one) (Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at hpow
  exact hpow

theorem pattern_bound {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (S : Finset ι) (f : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    ((patterns S f c).card : ℝ) ≤
      Real.exp (Real.exp (-L) * S.card + L * Module.finrank ℝ E) := by
  refine (Nat.cast_le.mpr (Finset.card_le_card_shatterer _)).trans (sparse_family_bound S _ hL ?_)
  intro T hT
  have h := Finset.mem_shatterer.mp hT
  exact ⟨shattered_subset h, Nat.cast_le.mpr (shattered_card h)⟩

def exceptions {ι : Type*} (S : Finset ι) (r : ℝ) : Finset (Finset ι) :=
  S.powerset.filter fun T => (T.card : ℝ) ≤ r

theorem mem_exceptions {ι : Type*} {S T : Finset ι} {r : ℝ} :
    T ∈ exceptions S r ↔ T ⊆ S ∧ (T.card : ℝ) ≤ r := by
  simp only [exceptions, Finset.mem_filter, Finset.mem_powerset]

theorem exceptions_bound {ι : Type*} (S : Finset ι) (r : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ((exceptions S r).card : ℝ) ≤ Real.exp (Real.exp (-L) * S.card + L * r) :=
  sparse_family_bound S _ hL (fun _ h => mem_exceptions.mp h)

end Divergent

end CircularLaw
