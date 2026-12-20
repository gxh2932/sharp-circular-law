import CircularLaw.DivProductProjection
import CircularLaw.DivColumnNorm
import CircularLaw.RowSliceUnexposedCoordinates
import CircularLaw.FiniteProductFibers
import CircularLaw.Marginal

/-!
# Exact Bernoulli parameter left by a square prefix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {N d s : ℕ}

theorem coordinate_probability (hd : d ≤ N) (j : Fin N) :
    uniformProbability (fun x : RowSlice N d => j ∈ x.val) = (d:ℝ) / N := by
  rcases Nat.eq_zero_or_pos d with rfl|hd0
  · have hh (x : RowSlice N 0) : x.val = ∅ := Finset.card_eq_zero.mp x.property
    simp [uniformProbability,hh]
  exact row_coordinate_probability hd0 hd j

def rate (J : Finset (Fin N)) (x : RowSlice N d) :=
  (rowSliceResidualDegree J x : ℝ) / (N - J.card : ℕ)

theorem rate_nonneg (J : Finset (Fin N)) (x : RowSlice N d) : 0 ≤ rate J x := by
  unfold rate
  positivity

theorem rate_small (J : Finset (Fin N)) (x : RowSlice N d) (h : 2*d ≤ N-J.card) :
    rate J x ≤ 1/2 := by
  unfold rate
  by_cases h0 : N-J.card = 0
  · simp [h0]
  have he : 2*rowSliceResidualDegree J x ≤ N-J.card :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast he

theorem rate_eq (J : Finset (Fin N)) (x : RowSlice N d) (j : Fin N) (hj : j ∉ J) :
    uniformProbability (fun y : RowSliceExposureFiber J x => j ∈ y.val.val) = rate J x := by
  let T := Finset.univ \ J
  let a : T := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let b := coordinateSubsetEquivFin T a
  let e := unexposedRowSliceEquiv J x
  have hh (y : RowSliceExposureFiber J x) : b ∈ (e y).val ↔ j ∈ y.val.val := by
    change (coordinateSubsetEquivFin T).toEmbedding a ∈
      ((y.val.val \ J).subtype (fun i => i ∈ T)).map (coordinateSubsetEquivFin T).toEmbedding ↔ _
    rw [Finset.mem_map', Finset.mem_subtype]
    simp [a,hj]
  have hT : T.card = N-J.card := by
    simp [T,Finset.card_sdiff_of_subset]
  have hd : rowSliceResidualDegree J x ≤ T.card := hT.symm ▸ residual_degree_le_unexposed_card J x
  have he := uniformProbability_reindex e (fun z => b ∈ z.val)
  rw [coordinate_probability hd b] at he
  simpa only [hh,rate,hT] using he

def seen (f : Fin s ↪ Fin N) := Finset.univ.map f

theorem seen_card (f : Fin s ↪ Fin N) : (seen f).card = s := by simp [seen]

def observed (J : Finset (Fin N)) (x : Fin s → RowSlice N d) :=
  fun i => rowSliceExposedSupport J (x i)

theorem observed_rate {J : Finset (Fin N)} {x y : Fin s → RowSlice N d}
    (h : observed J x = observed J y) (i : Fin s) : rate J (x i) = rate J (y i) := by
  have he : rowSliceExposedSupport J (x i) = rowSliceExposedSupport J (y i) := congrFun h i
  unfold rate rowSliceResidualDegree
  rw [he]

theorem observed_sample (f : Fin s ↪ Fin N) (z : ℂ) {x y : Fin s → RowSlice N d}
    (h : observed (seen f) x = observed (seen f) y) : sample f z x = sample f z y := by
  ext i j
  have hu : f j ∈ seen f := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have he : rowSliceExposedSupport (seen f) (x i) = rowSliceExposedSupport (seen f) (y i) :=
    congrFun h i
  have hh : f j ∈ (x i).val ↔ f j ∈ (y i).val := by
    simpa only [rowSliceExposedSupport, Finset.mem_inter, hu, and_true] using
      (show f j ∈ rowSliceExposedSupport (seen f) (x i) ↔
        f j ∈ rowSliceExposedSupport (seen f) (y i) by rw [he])
  simp only [sample_apply,rowEntry,hh]

end Divergent

end CircularLaw
