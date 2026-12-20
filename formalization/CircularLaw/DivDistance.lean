import CircularLaw.TalagrandFiniteMoment
import CircularLaw.KernelProbabilityAssembly
import CircularLaw.Hypergeometric

/-!
# Concentration from a separation in the number of changed coordinates
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped BigOperators
variable {α : Type*} {n k : ℕ}

theorem mask_bound {A : Set (Fin n → α)} (ha : A.Nonempty) {x : Fin n → α}
    (h : ∀ y ∈ A, (k : ℝ) ≤ 4 * ∑ i, talagrandMask x y i) :
    (k : ℝ)^2 ≤ 16 * n * talagrandConvexDistance A x ^ 2 := by
  obtain ⟨v,hv,he⟩ := talagrandConvexDistance_attained ha x
  obtain ⟨β,hβ,w,y,hw,h1,hy,hV⟩ := talagrandMaskHull_weights hv
  letI := hβ
  have hm : (k : ℝ) ≤ 4 * ∑ i, v i := by
    rw [← hV]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, w j * (k : ℝ) := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ j, w j * (4 * ∑ i, talagrandMask x (y j) i) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _ (hy j)) (hw j)
      _ = _ := by simp only [← Finset.mul_sum, mul_left_comm (w _) (4 : ℝ)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => v i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  rw [he, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg k) hm 2, hc]

def rankError (n k : ℕ) : ℝ := 2 / Real.exp ((k : ℝ)^2 / (1024 * n))

theorem rankError_pos (n k : ℕ) : 0 < rankError n k := by unfold rankError; positivity

variable [Fintype α]

def weights (n : ℕ) (α : Type*) [Fintype α] : Fin n → α → ℝ :=
  fun _ _ => (Fintype.card α : ℝ)⁻¹

theorem uniform_average (f : (Fin n → α) → ℝ) :
    finiteProductExpectation (weights n α) f = finiteMean f := by
  simp only [finiteProductExpectation, finiteProductWeight, weights, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, finiteMean, Fintype.card_fun, Nat.cast_pow,
    inv_pow, ← Finset.mul_sum, div_eq_mul_inv]
  ring

theorem separated [Nonempty α] (hn : 0 < n) (E F : (Fin n → α) → Prop)
    (hE : uniformProbability (fun x => ¬E x) ≤ 1 / 2)
    (h : ∀ x, F x → ∀ y, E y → (k : ℝ) ≤ 4 * ∑ i, talagrandMask x y i) :
    uniformProbability F ≤ rankError n k := by
  let A := {x | E x}
  have hW : ∀ i t, 0 ≤ weights n α i t := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1 : ∀ i, ∑ t, weights n α i t = 1 := by
    intro i
    have hp := Fintype.card_pos (α := α)
    simp [weights, hp.ne']
  have hp : 1 / 2 ≤ finiteProductEventMass (weights n α) A := by
    rw [finiteProductEventMass, uniform_average, finiteMean_indicator]
    rw [uniformProbability_not] at hE
    change 1 / 2 ≤ uniformProbability E
    linarith
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hp
  have ha := finiteProductEventMass_pos_nonempty hpos
  have ht := talagrand_finite_product_moment hW h1 A hpos
  rw [uniform_average] at ht
  refine le_trans (finite_uniform_markov F _ (Real.exp_pos ((k : ℝ)^2 / (1024 * n)))
    (fun x => (Real.exp_pos (talagrandConvexDistance A x ^ 2 / 64)).le) ?_) ?_
  · intro x hx
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1024 * n)]
    linarith only [mask_bound ha (x := x) (h x hx)]
  · apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    exact ht.trans ((div_le_iff₀ hpos).mpr (by linarith))

end Divergent

end CircularLaw
