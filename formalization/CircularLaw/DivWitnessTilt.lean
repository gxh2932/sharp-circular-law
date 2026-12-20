import CircularLaw.SliceResampling
import CircularLaw.IndependentLowerTail
import CircularLaw.BernoulliAmbientSmallSetExpansion
import CircularLaw.KernelProbabilityAssembly

/-!
# A two-factor lower-tail bound for row witnesses
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- The factors for matched labels are left unexponentiated. This is
essential when the support entropy per point greatly exceeds the degree. -/
theorem witness_tilt {ρ α : Type*} [Fintype ρ] [Fintype α] [Nonempty α]
    (I : Finset ρ) (E : ρ → α → Prop) {p t : ℝ}
    (ht : 0 ≤ t) (het : Real.exp (-t) ≤ 1 / 2)
    (hin : ∀ i ∈ I, 1 - uniformProbability (E i) ≤ p)
    (hout : ∀ i ∉ I, p / 2 ≤ uniformProbability (E i))
    (u : ℝ) :
    uniformProbability (fun x : ρ → α => (coordinateEventCount E x : ℝ) < u) ≤
      Real.exp (t * u) * (p + Real.exp (-t)) ^ I.card *
        Real.exp (-((Fintype.card ρ - I.card : ℕ) : ℝ) * p / 4) := by
  let f := fun x : ρ → α => Real.exp (-t * coordinateEventCount E x)
  have hmark := finite_uniform_markov
    (fun x : ρ → α => (coordinateEventCount E x : ℝ) < u) f
    (Real.exp_pos (-t * u)) (fun _ => (Real.exp_pos _).le)
    (fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.le (neg_nonpos.mpr ht)))
  have hprod : finiteMean f ≤ ∏ i, if i ∈ I then p + Real.exp (-t)
      else Real.exp (-p / 4) := by
    unfold f
    rw [coordinate_success_laplace]
    apply Finset.prod_le_prod
    · intro i _
      nlinarith [uniformProbability_le_one (E i),
        mul_nonneg (uniformProbability_nonneg (E i)) (Real.exp_pos (-t)).le]
    intro i _
    by_cases hi : i ∈ I
    · rw [if_pos hi]
      nlinarith [hin i hi,
        mul_le_mul_of_nonneg_right (uniformProbability_le_one (E i)) (Real.exp_pos (-t)).le]
    · rw [if_neg hi]
      nlinarith [hout i hi, Real.add_one_le_exp (-p / 4),
        mul_le_mul_of_nonneg_left het (uniformProbability_nonneg (E i))]
  apply hmark.trans
  apply (div_le_div_of_nonneg_right hprod (Real.exp_pos _).le).trans_eq
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← Real.exp_nat_mul]
  have hI : (Finset.univ.filter fun i => i ∈ I) = I := by ext; simp
  have hc : (Finset.univ.filter fun i => i ∉ I) = Iᶜ := by ext; simp
  rw [hI, hc, Finset.card_compl, div_eq_mul_inv, ← Real.exp_neg]
  rw [show -(-t * u) = t * u by ring,
    show ((Fintype.card ρ - I.card : ℕ) : ℝ) * (-p / 4) =
      -((Fintype.card ρ - I.card : ℕ) : ℝ) * p / 4 by ring]
  ring

end Divergent

end CircularLaw
