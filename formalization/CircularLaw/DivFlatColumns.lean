import CircularLaw.DivergentCircularLaw
import CircularLaw.CharacteristicRootShift

/-!
# Identical columns produce an atom at the origin
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix ENNReal

variable {n : ℕ}

theorem flat_multiplicity (A : Matrix (Fin n) (Fin n) ℂ)
    (T : Finset (Fin n)) (c : ℂ) (h : ∀ j ∈ T, ∀ i, A i j = c) :
    T.card ≤ A.charpoly.roots.count 0 + 1 := by
  let L : (Fin n → ℂ) →ₗ[ℂ] ((Tᶜ : Finset (Fin n)) → ℂ) := LinearMap.pi fun i : (Tᶜ : Finset (Fin n)) =>
    LinearMap.proj i.val
  let P : (Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ i : Fin n, LinearMap.proj i
  let F := L.prod P
  have hk : LinearMap.ker F ≤ LinearMap.ker A.toLin' := by
    intro v hv
    have he := LinearMap.mem_ker.mp hv
    have hz : ∑ i, v i = 0 := by
      have hp : P v = 0 := congrArg Prod.snd he
      simpa [P,LinearMap.sum_apply] using hp
    have hout : ∀ j ∉ T, v j = 0 := fun j hj =>
      congrFun (congrArg Prod.fst he) (⟨j,Finset.mem_compl.mpr hj⟩ : (Tᶜ : Finset (Fin n)))
    apply LinearMap.mem_ker.mpr
    ext i
    change ∑ j, A i j * v j = 0
    calc
      _ = ∑ j, c * v j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ T
        · rw [h j hj i]
        simp [hout j hj]
      _ = 0 := by rw [← Finset.mul_sum,hz,mul_zero]
  have hdim := F.finrank_range_add_finrank_ker
  have hl := (LinearMap.range F).finrank_le
  simp [Module.finrank_prod] at hl
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  have hbound := LinearMap.finrank_eigenspace_le A.toLin' 0
  rw [Module.End.eigenspace_zero,Matrix.charpoly_toLin'] at hbound
  rw [Polynomial.count_roots]
  have he := (Submodule.finrank_mono hk).trans hbound
  have he' : T.card ≤ n := by simpa using Finset.card_le_univ T
  omega

theorem zero_mass (A : Matrix (Fin n) (Fin n) ℂ) :
    (empiricalSpectralMeasure A).real {0} = (A.charpoly.roots.count 0:ℝ)/n := by
  rw [Measure.real_def,empiricalSpectralMeasure_singleton,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,div_eq_inv_mul]

end Divergent

end CircularLaw
