import CircularLaw.DivDifference

/-!
# Removing sampled heavy coordinates and a small number of singular directions
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {s n N d k r : ℕ} {z : ℂ}

def mask (I : Finset (Fin s)) : EuclideanSpace ℂ (Fin s) →ₗ[ℂ] EuclideanSpace ℂ (Fin s) where
  toFun v := coordinateRestrictedVector v I
  map_add' x y := by
    ext i
    by_cases hi : i ∈ I <;> simp [coordinate_restricted_vector_apply,hi]
  map_smul' a x := by
    ext i
    by_cases hi : i ∈ I <;> simp [coordinate_restricted_vector_apply,hi]

theorem mask_at (I : Finset (Fin s)) (v : EuclideanSpace ℂ (Fin s)) (i : Fin s) :
    mask I v i = if i ∈ I then v i else 0 := by
  change coordinateRestrictedVector v I i = _
  by_cases hi : i ∈ I <;> simp [coordinate_restricted_vector_apply,hi]

theorem mask_energy (I : Finset (Fin s)) (v : EuclideanSpace ℂ (Fin s)) :
    ‖mask I v‖^2 = ∑ i ∈ I, ‖v i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_filter_of_ne (s := Finset.univ)
    (p := fun i => i ∈ I) (by intro i _ hi; contrapose! hi; simp [mask_at,hi])]
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl fun i hi => by simp [mask_at,hi]

theorem mask_norm_le (I : Finset (Fin s)) (v : EuclideanSpace ℂ (Fin s)) :
    ‖mask I v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mask_energy,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem mask_preserves (Q : Matrix (Fin s) (Fin s) ℂ) (I : Finset (Fin s))
    (hQ : ∀ i ∉ I, ∀ j, Q j i = 0) (v : EuclideanSpace ℂ (Fin s)) :
    Q.toEuclideanLin (mask I v) = Q.toEuclideanLin v := by
  ext j
  change (∑ i, Q j i * mask I v i) = ∑ i, Q j i * v i
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · simp [mask_at,hi]
  rw [hQ i hi,zero_mul,zero_mul]

theorem trim (V : Submodule ℂ (EuclideanSpace ℂ (Fin s)))
    (I F : Finset (Fin s)) (Q : Matrix (Fin s) (Fin s) ℂ) (hr : r ≤ s) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin s)), W ≤ V ∧
      Module.finrank ℂ V ≤ Module.finrank ℂ W + F.card + r ∧
      (∀ v ∈ W, ∀ i ∈ F, v i = 0) ∧ (∀ v ∈ W, mask I v ∈ tailSpace Q hr) := by
  let L : EuclideanSpace ℂ (Fin s) →ₗ[ℂ] (F → ℂ) :=
    LinearMap.pi fun i : F => EuclideanSpace.projₗ i.val
  let T := L.prod ((leadingCompressedRows Q hr).toEuclideanLin.comp (mask I))
  refine ⟨V ⊓ LinearMap.ker T,inf_le_left,?_,?_,?_⟩
  · have h₁ := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker T)
    have h₂ := (V ⊔ LinearMap.ker T).finrank_le
    have h₃ := T.finrank_range_add_finrank_ker
    have h₄ := (LinearMap.range T).finrank_le
    simp [Module.finrank_prod] at h₄
    omega
  · intro v hv i hi
    have he := LinearMap.mem_ker.mp hv.2
    exact congrFun (congrArg Prod.fst he) (⟨i,hi⟩ : F)
  · intro v hv
    exact LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp hv.2))

end Divergent

end CircularLaw
