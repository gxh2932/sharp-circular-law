import CircularLaw.RowSlicePartialExposure

/-!
# Reindexing exposed row fibers to ordinary residual slices

The unexposed coordinate set is enumerated only after it is prescribed.
Its exact uniform residual support law and its complex linear form agree
with an ordinary row slice of the smaller dimension.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace CircularLaw

def coordinateSubsetEquivFin {n : ℕ} (T : Finset (Fin n)) : T ≃ Fin T.card :=
  (Fintype.equivFin T).trans (finCongr (Fintype.card_coe T))

def rowSliceSupportedEquiv {n : ℕ} (T : Finset (Fin n)) (r : ℕ) :
    {row : RowSlice n r // row.val ⊆ T} ≃ RowSlice T.card r where
  toFun row := ⟨(row.val.val.subtype (fun j => j ∈ T)).map (coordinateSubsetEquivFin T).toEmbedding, by
    rw [Finset.card_map, Finset.card_subtype]
    have hFilter : row.val.val.filter (fun j => j ∈ T) = row.val.val :=
      Finset.filter_eq_self.mpr row.property
    rw [hFilter, row.val.property]⟩
  invFun rest := ⟨⟨rest.val.map ((coordinateSubsetEquivFin T).symm.toEmbedding.trans (Function.Embedding.subtype _)), by
    rw [Finset.card_map, rest.property]⟩, by
    intro j hj
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hj
    exact ((coordinateSubsetEquivFin T).symm p).property⟩
  left_inv row := by
    apply Subtype.ext
    apply Subtype.ext
    change ((row.val.val.subtype (fun j => j ∈ T)).map (coordinateSubsetEquivFin T).toEmbedding).map
      ((coordinateSubsetEquivFin T).symm.toEmbedding.trans (Function.Embedding.subtype _)) = row.val.val
    rw [Finset.map_map]
    have hEmbedding : (coordinateSubsetEquivFin T).toEmbedding.trans
        ((coordinateSubsetEquivFin T).symm.toEmbedding.trans (Function.Embedding.subtype _)) = Function.Embedding.subtype _ := by
      ext j
      simp
    rw [hEmbedding]
    exact Finset.subtype_map_of_mem (fun _ hj => row.property hj)
  right_inv rest := by
    apply Subtype.ext
    ext j
    change j ∈ ((rest.val.map ((coordinateSubsetEquivFin T).symm.toEmbedding.trans
      (Function.Embedding.subtype _))).subtype (fun j => j ∈ T)).map (coordinateSubsetEquivFin T).toEmbedding ↔ j ∈ rest.val
    constructor
    · intro hj
      obtain ⟨p, hp, hpj⟩ := Finset.mem_map.mp hj
      have hpOriginal := Finset.mem_subtype.mp hp
      obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp hpOriginal
      have hSubtype : (coordinateSubsetEquivFin T).symm q = p := Subtype.ext hqp
      have hqj : q = j := by
        simpa only [Equiv.apply_symm_apply] using (congrArg (coordinateSubsetEquivFin T) hSubtype).trans hpj
      exact hqj ▸ hq
    · intro hj
      refine Finset.mem_map.mpr ⟨(coordinateSubsetEquivFin T).symm j, ?_, Equiv.apply_symm_apply _ _⟩
      apply Finset.mem_subtype.mpr
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩

def unexposedRowSliceEquiv {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d) :
    RowSliceExposureFiber J reference ≃
      RowSlice (Finset.univ \ J).card (rowSliceResidualDegree J reference) :=
  (rowSlicePartialExposureEquiv J reference).trans
    (rowSliceSupportedEquiv (Finset.univ \ J) (rowSliceResidualDegree J reference))

def unexposedCoordinateValues {n : ℕ} (J : Finset (Fin n)) (y : Fin n → ℂ) :
    Fin (Finset.univ \ J).card → ℂ :=
  fun j => y ((coordinateSubsetEquivFin (Finset.univ \ J)).symm j).val

theorem supported_row_linear_form_reindex {n r : ℕ} (T : Finset (Fin n))
    (row : {row : RowSlice n r // row.val ⊆ T}) (y : Fin n → ℂ) :
    rowLinearForm row.val y = rowLinearForm (rowSliceSupportedEquiv T r row)
      (fun j => y ((coordinateSubsetEquivFin T).symm j).val) := by
  rw [rowLinearForm_eq_support_sum, rowLinearForm_eq_support_sum]
  change (∑ j ∈ row.val.val, y j) =
    ∑ j ∈ (row.val.val.subtype (fun j => j ∈ T)).map (coordinateSubsetEquivFin T).toEmbedding,
      y ((coordinateSubsetEquivFin T).symm j).val
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  apply Finset.sum_bij (fun j hj => (⟨j, row.property hj⟩ : T))
  · intro j hj
    exact Finset.mem_subtype.mpr hj
  · intro j _ k _ h
    exact congrArg Subtype.val h
  · intro j hj
    exact ⟨j.val, Finset.mem_subtype.mp hj, rfl⟩
  · intro j _
    rfl

theorem exposed_row_linear_form_reindex {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d)
    (row : RowSliceExposureFiber J reference) (y : Fin n → ℂ) :
    rowLinearForm row.val y = (∑ j ∈ rowSliceExposedSupport J reference, y j) +
      rowLinearForm (unexposedRowSliceEquiv J reference row) (unexposedCoordinateValues J y) := by
  calc
    _ = (∑ j ∈ rowSliceExposedSupport J reference, y j) +
        rowLinearForm (rowSlicePartialExposureEquiv J reference row).val y :=
      exposed_row_linear_form_split J reference row y
    _ = _ := congrArg (fun w : ℂ => (∑ j ∈ rowSliceExposedSupport J reference, y j) + w)
      (supported_row_linear_form_reindex (Finset.univ \ J)
        (rowSlicePartialExposureEquiv J reference row) y)

theorem exposed_row_small_ball_residual_slice_eq {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d)
    (y : Fin n → ℂ) (z : ℂ) (r : ℝ) :
    uniformProbability (fun row : RowSliceExposureFiber J reference => ‖rowLinearForm row.val y - z‖ ≤ r) =
      uniformProbability (fun rest : RowSlice (Finset.univ \ J).card (rowSliceResidualDegree J reference) =>
        ‖rowLinearForm rest (unexposedCoordinateValues J y) -
          (z - ∑ j ∈ rowSliceExposedSupport J reference, y j)‖ ≤ r) := by
  have hEvent : (fun row : RowSliceExposureFiber J reference => ‖rowLinearForm row.val y - z‖ ≤ r) =
      (fun row => ‖rowLinearForm (unexposedRowSliceEquiv J reference row) (unexposedCoordinateValues J y) -
        (z - ∑ j ∈ rowSliceExposedSupport J reference, y j)‖ ≤ r) := by
    funext row
    rw [exposed_row_linear_form_reindex]
    congr 2
    ring
  rw [hEvent]
  exact uniformProbability_reindex (unexposedRowSliceEquiv J reference)
    (fun rest : RowSlice (Finset.univ \ J).card (rowSliceResidualDegree J reference) =>
      ‖rowLinearForm rest (unexposedCoordinateValues J y) -
        (z - ∑ j ∈ rowSliceExposedSupport J reference, y j)‖ ≤ r)

end CircularLaw
