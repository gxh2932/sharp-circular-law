import CircularLaw.DivSignMass
import CircularLaw.FourierBasisMass

/-!
# Scalar tests of an orthogonal projection by random sign combinations
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped InnerProductSpace

variable {s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin s))}

def leverage (V : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (i : Fin s) :=
  ‖V.starProjection (EuclideanSpace.single i 1)‖

def heavySet (V : Submodule ℂ (EuclideanSpace ℂ (Fin s))) (t : ℝ) :=
  Finset.univ.filter (fun i => 2*t ≤ leverage V i)

def signWeights (B : OrthonormalBasis κ ℂ V) (x : κ → Bool) (i : Fin s) :=
  rademacherLinearForm (fun j => star ((B j).val i)) x

def columnTest (a : Fin s → ℂ) (y : EuclideanSpace ℂ (Fin s)) :=
  ∑ i, a i * y i

theorem weights_large (B : OrthonormalBasis κ ℂ V) {t : ℝ} (ht : 0 < t)
    (i : Fin s) (hi : i ∈ heavySet V t) :
    1/10 ≤ uniformProbability (fun x => t ≤ ‖signWeights B x i‖) := by
  apply sign_large _ ht
  simp only [norm_star]
  change 4*t^2 ≤ basisCoordinateEnergy B i
  rw [basis_coordinate_energy_eq_projection, show (fun a b : Fin s => propDecidable (a=b)) =
    instDecidableEqFin s from Subsingleton.elim _ _]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) (Finset.mem_filter.mp hi).2 2
  unfold leverage at hh
  rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num] at hh
  exact hh

omit [DecidableEq κ] in
theorem sign_identity (B : OrthonormalBasis κ ℂ V) (x : κ → Bool)
    (y : EuclideanSpace ℂ (Fin s)) :
    columnTest (signWeights B x) y =
      rademacherLinearForm (fun j => ⟪(B j).val,y⟫_ℂ) x := by
  simp only [columnTest,signWeights,rademacherLinearForm,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sign_energy (B : OrthonormalBasis κ ℂ V) (y : EuclideanSpace ℂ (Fin s)) :
    finiteMean (fun x => ‖columnTest (signWeights B x) y‖^2) = ‖V.starProjection y‖ ^ 2 := by
  simp only [sign_identity,sign_second,orthogonal_projection_basis_energy V B]

theorem signs_good (B : OrthonormalBasis κ ℂ V) {t : ℝ} (ht : 0 < t)
    (q : Fin s → ℝ) (hq : ∀ i, 0 ≤ q i)
    {J : ℝ} (hJ : 0 < J) (hm : J ≤ ∑ i ∈ heavySet V t, q i) :
    1/20 ≤ uniformProbability (fun x =>
      J/20 ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ ‖signWeights B x i‖), q i) := by
  refine (weighted_many q (heavySet V t) (fun i x => t ≤ ‖signWeights B x i‖) hq
    (hJ.trans_le hm) (weights_large B ht)).trans (uniformProbability_mono ?_)
  intro x hx
  refine le_trans (div_le_div_of_nonneg_right hm (by norm_num)) (le_trans hx ?_)
  rw [Finset.sum_filter]
  simp only [mul_ite, mul_one,mul_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => by split <;> simp [hq i])

end Divergent

end CircularLaw
