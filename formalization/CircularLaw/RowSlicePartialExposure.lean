import CircularLaw.RowSliceSupportContainment
import CircularLaw.FiniteProductFibers
import CircularLaw.RowSliceScalarSmallBall

/-!
# Exact slices after exposing a prescribed coordinate set

The observed support inside J is fixed. The residual support is uniform
among subsets of the complement with exactly d-|observed| elements. This
is an exact fiber equivalence, without Bernoulli-coordinate independence.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace CircularLaw

def rowSliceExposedSupport {n d : ℕ} (J : Finset (Fin n)) (row : RowSlice n d) : Finset (Fin n) :=
  row.val ∩ J

def rowSliceResidualDegree {n d : ℕ} (J : Finset (Fin n)) (row : RowSlice n d) : ℕ :=
  d - (rowSliceExposedSupport J row).card

abbrev RowSliceExposureFiber {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d) :=
  {row : RowSlice n d // rowSliceExposedSupport J row = rowSliceExposedSupport J reference}

abbrev RowSliceComplementSupport {n : ℕ} (J : Finset (Fin n)) (r : ℕ) :=
  {row : RowSlice n r // row.val ⊆ Finset.univ \ J}

theorem exposed_row_support_card_le {n d : ℕ} (J : Finset (Fin n)) (row : RowSlice n d) :
    (rowSliceExposedSupport J row).card ≤ d := by
  exact (Finset.card_le_card Finset.inter_subset_left).trans_eq row.property

theorem residual_row_support_card {n d : ℕ} (J : Finset (Fin n)) (row : RowSlice n d) :
    (row.val \ J).card = rowSliceResidualDegree J row := by
  rw [Finset.card_sdiff, Finset.inter_comm, row.property]
  rfl

def rowSlicePartialExposureEquiv {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d) :
    RowSliceExposureFiber J reference ≃ RowSliceComplementSupport J (rowSliceResidualDegree J reference) where
  toFun row := ⟨⟨row.val.val \ J, by
    rw [residual_row_support_card]
    unfold rowSliceResidualDegree
    rw [row.property]⟩, fun j hj =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hj).2⟩⟩
  invFun rest := ⟨⟨rowSliceExposedSupport J reference ∪ rest.val.val, by
    have hDis : Disjoint (rowSliceExposedSupport J reference) rest.val.val :=
      Finset.disjoint_left.mpr (fun j hj hk =>
        (Finset.mem_sdiff.mp (rest.property hk)).2 (Finset.mem_inter.mp hj).2)
    rw [Finset.card_union_of_disjoint hDis, rest.val.property]
    exact Nat.add_sub_of_le (exposed_row_support_card_le J reference)⟩, by
    change (rowSliceExposedSupport J reference ∪ rest.val.val) ∩ J = rowSliceExposedSupport J reference
    have hDis : Disjoint rest.val.val J := Finset.disjoint_left.mpr
      (fun j hj hk => (Finset.mem_sdiff.mp (rest.property hj)).2 hk)
    have hA : rowSliceExposedSupport J reference ∩ J = rowSliceExposedSupport J reference := by
      ext j
      simp [rowSliceExposedSupport]
    rw [Finset.union_inter_distrib_right, hA,
      Finset.disjoint_iff_inter_eq_empty.mp hDis, Finset.union_empty]⟩
  left_inv row := by
    apply Subtype.ext
    apply Subtype.ext
    change rowSliceExposedSupport J reference ∪ (row.val.val \ J) = row.val.val
    ext j
    have hObs := congrArg (fun S : Finset (Fin n) => j ∈ S) row.property
    simp only [rowSliceExposedSupport, Finset.mem_inter] at hObs
    simp only [rowSliceExposedSupport, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  right_inv rest := by
    apply Subtype.ext
    apply Subtype.ext
    change (rowSliceExposedSupport J reference ∪ rest.val.val) \ J = rest.val.val
    ext j
    have hRest (hj : j ∈ rest.val.val) : j ∉ J := (Finset.mem_sdiff.mp (rest.property hj)).2
    simp only [rowSliceExposedSupport, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto

theorem card_row_slice_exposure_fiber {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d) :
    Nat.card (RowSliceExposureFiber J reference) = (n - J.card).choose (rowSliceResidualDegree J reference) := by
  rw [Nat.card_congr (rowSlicePartialExposureEquiv J reference), card_row_slices_supported_in,
    Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]

theorem row_slice_partial_exposure_probability {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d)
    (E : RowSliceComplementSupport J (rowSliceResidualDegree J reference) → Prop) :
    uniformProbability (fun row : RowSliceExposureFiber J reference => E (rowSlicePartialExposureEquiv J reference row)) =
      uniformProbability E := uniformProbability_reindex (rowSlicePartialExposureEquiv J reference) E

theorem residual_degree_le_unexposed_card {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d) :
    rowSliceResidualDegree J reference ≤ n - J.card := by
  have hSub : reference.val \ J ⊆ Finset.univ \ J :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl J)
  have h := Finset.card_le_card hSub
  rw [residual_row_support_card, Finset.card_sdiff_of_subset (Finset.subset_univ J),
    Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem exposed_row_linear_form_split {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d)
    (row : RowSliceExposureFiber J reference) (y : Fin n → ℂ) :
    rowLinearForm row.val y = (∑ j ∈ rowSliceExposedSupport J reference, y j) +
      rowLinearForm (rowSlicePartialExposureEquiv J reference row).val y := by
  rw [rowLinearForm_eq_support_sum, rowLinearForm_eq_support_sum]
  change (∑ j ∈ row.val.val, y j) = (∑ j ∈ rowSliceExposedSupport J reference, y j) +
    ∑ j ∈ row.val.val \ J, y j
  have hSum := congrArg (fun S : Finset (Fin n) => ∑ j ∈ S, y j) row.property
  change (∑ j ∈ rowSliceExposedSupport J row.val, y j) =
    (∑ j ∈ rowSliceExposedSupport J reference, y j) at hSum
  rw [← hSum]
  have hUnion : (row.val.val ∩ J) ∪ (row.val.val \ J) = row.val.val := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  calc
    _ = ∑ j ∈ (row.val.val ∩ J) ∪ (row.val.val \ J), y j :=
      congrArg (fun S : Finset (Fin n) => ∑ j ∈ S, y j) hUnion.symm
    _ = _ := Finset.sum_union (Finset.disjoint_left.mpr
      (fun j hj hk => (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mp hj).2))

theorem exposed_row_scalar_small_ball_eq {n d : ℕ} (J : Finset (Fin n)) (reference : RowSlice n d)
    (y : Fin n → ℂ) (z : ℂ) (r : ℝ) :
    uniformProbability (fun row : RowSliceExposureFiber J reference => ‖rowLinearForm row.val y - z‖ ≤ r) =
      uniformProbability (fun rest : RowSliceComplementSupport J (rowSliceResidualDegree J reference) =>
        ‖rowLinearForm rest.val y - (z - ∑ j ∈ rowSliceExposedSupport J reference, y j)‖ ≤ r) := by
  have hEvent : (fun row : RowSliceExposureFiber J reference => ‖rowLinearForm row.val y - z‖ ≤ r) =
      (fun row => ‖rowLinearForm (rowSlicePartialExposureEquiv J reference row).val y -
        (z - ∑ j ∈ rowSliceExposedSupport J reference, y j)‖ ≤ r) := by
    funext row
    rw [exposed_row_linear_form_split]
    congr 2
    ring
  rw [hEvent]
  exact row_slice_partial_exposure_probability J reference
    (fun rest => ‖rowLinearForm rest.val y - (z - ∑ j ∈ rowSliceExposedSupport J reference, y j)‖ ≤ r)

end CircularLaw
