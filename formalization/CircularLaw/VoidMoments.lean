import CircularLaw.SharpCriterion
import CircularLaw.RowSliceOutNeighbours

/-!
# The exact expected number of zero columns and a negative covariance bound
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Void

open Divergent

variable {n d : ℕ}

def chance (n d : ℕ) := (1-(d : ℝ)/n)^n
def expected (n d : ℕ) := (n : ℝ) * chance n d

def mark (j : Fin n) (x : RowSliceMatrix n d) : ℝ := if j ∈ flat 0 x then 1 else 0

theorem column (hd : d ≤ n) (j : Fin n) :
    finiteMean (mark (d := d) j) = chance n d := by
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty hd
  have he (y : RowSlice n d) : rowEntry y j = 0 ↔ j ∉ y.val := by
    by_cases hh : j ∈ y.val <;> simp [rowEntry,hh]
  unfold mark
  rw [finiteMean_indicator (fun x : RowSliceMatrix n d => j ∈ flat 0 x), flat_column]
  simp only [he, uniformProbability_not, coordinate_probability hd, chance]

theorem pair (hn : 0 < n) (hd : d ≤ n) (j k : Fin n) (h : j ≠ k) :
    finiteMean (fun x : RowSliceMatrix n d => mark j x * mark k x) ≤ (chance n d)^2 := by
  let E (x : RowSliceMatrix n d) := j ∈ flat 0 x ∧ k ∈ flat 0 x
  have hi (x : RowSliceMatrix n d) : mark j x * mark k x = if E x then 1 else 0 := by
    by_cases hj : j ∈ flat 0 x <;> by_cases hk : k ∈ flat 0 x <;> simp [mark,E,hj,hk]
  simp_rw [hi]
  rw [finiteMean_indicator E]
  have ht := row_slice_out_neighbour_void_probability hn hd (Finset.univ : Finset (Fin n)) {j,k}
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair h] at ht
  apply (uniformProbability_mono ?_).trans ht
  rintro x ⟨hj,hk⟩ l hl
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro ho
  obtain ⟨i,_,hi'⟩ := (mem_rowSliceOutNeighbours _ _ _).mp ho
  have hv : l ∈ flat 0 x := by
    rcases Finset.mem_insert.mp hl with h₁|h₁
    · exact h₁.symm ▸ hj
    · exact (Finset.mem_singleton.mp h₁).symm ▸ hk
  have hc : rowEntry (x i) l = 0 := (Finset.mem_filter.mp hv).2 i
  simp [rowEntry,hi'] at hc

theorem sum_mark (x : RowSliceMatrix n d) :
    ((flat 0 x).card : ℝ) = ∑ j, mark j x := by
  simp [mark]

theorem mean (hd : d ≤ n) :
    finiteMean (fun x : RowSliceMatrix n d => ((flat 0 x).card : ℝ)) = expected n d := by
  simp_rw [sum_mark]
  rw [finiteMean_finset_sum _ (fun j x => mark j x)]
  simp [column hd, expected]

theorem second (hn : 0 < n) (hd : d ≤ n) :
    finiteMean (fun x : RowSliceMatrix n d => ((flat 0 x).card : ℝ)^2) ≤
      expected n d ^ 2 + expected n d := by
  have he (i j : Fin n) : finiteMean (fun x : RowSliceMatrix n d => mark i x * mark j x) ≤
      (chance n d)^2 + if j = i then chance n d else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      have hj (x : RowSliceMatrix n d) : mark i x * mark i x = mark i x := by
        unfold mark
        split <;> simp
      simp_rw [hj]
      rw [column hd]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [if_neg (Ne.symm h),add_zero]
      exact pair hn hd i j h
  simp_rw [sum_mark, sq (∑ i, mark i _), Finset.sum_mul, Finset.mul_sum]
  rw [finiteMean_finset_sum _ (fun i x => ∑ j, mark i x * mark j x)]
  have hm (i : Fin n) := finiteMean_finset_sum Finset.univ
    (fun j x => mark i (x : RowSliceMatrix n d) * mark j x)
  simp_rw [hm]
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j).trans_eq
    (by simp [Finset.sum_add_distrib, expected]; ring)

theorem variance (hn : 0 < n) (hd : d ≤ n) :
    finiteMean (fun x : RowSliceMatrix n d => (((flat 0 x).card : ℝ)-expected n d)^2) ≤
      expected n d := by
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty hd
  simp_rw [sub_sq]
  rw [finiteMean_add,finiteMean_sub,finiteMean_const,finiteMean_mul_const,finiteMean_const_mul,
    mean hd]
  linarith [second hn hd]

end Void

end CircularLaw
