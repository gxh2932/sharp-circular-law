import CircularLaw.DivColumnPairs

/-!
# Many pairs controlled by a single incidence and a bounded column
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {M N d : ℕ}

theorem adjoint_total (a : Fin M ↪ Fin N) (x : Fin M → RowSlice N d) :
    ∑ i, matrixRowL1Mass (visible a x)ᴴ i ≤ (M : ℝ) * d := by
  simp only [matrixRowL1Mass, Matrix.conjTranspose_apply, norm_star]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin M, (d : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (visible_mass a x i).le.trans (Nat.cast_le.mpr (visible_card a (x i)))
    _ = _ := by simp

namespace Pairing

variable (P : Pairing M)

def uniquePairs (a : Fin M ↪ Fin N) (x : Fin M → RowSlice N d)
    (S : Finset (Fin M)) : Finset (Fin M) :=
  P.L.filter fun j => a j ∈ singleBoxes x S (P.box a)

theorem unique_pairs_count (a : Fin M ↪ Fin N) (x : Fin M → RowSlice N d)
    (S : Finset (Fin M)) :
    (singleBoxes x S (P.box a)).card + M ≤ (P.uniquePairs a x S).card + N + 1 := by
  have hcover : singleBoxes x S (P.box a) ⊆
      (P.uniquePairs a x S).map a ∪ (P.L.map a ∪ P.R.map a)ᶜ := by
    intro j hj
    by_cases h : j ∈ P.L.map a
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_union.mpr (.inl
        (Finset.mem_map.mpr ⟨l, Finset.mem_filter.mpr ⟨hl,hj⟩, rfl⟩))
    · refine Finset.mem_union.mpr (.inr (Finset.mem_compl.mpr ?_))
      intro hc
      have hr := (Finset.mem_union.mp hc).resolve_left h
      obtain ⟨t, -, he, -⟩ := (singles_iff _ _ _).mp hj
      exact P.box_avoid a t.2 (he.symm ▸ hr)
  have hd : Disjoint (P.L.map a) (P.R.map a) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.disjoint_left.mp P.disj hl (by simpa using hk)
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hc := Finset.card_le_univ (P.L.map a ∪ P.R.map a)
  simp only [Finset.card_compl, Finset.card_union_of_disjoint hd, Finset.card_map,
    Fintype.card_fin] at h hc
  have := P.cover
  omega

theorem many_pairs (a : Fin M ↪ Fin N) (x : Fin M → RowSlice N d)
    (S : Finset (Fin M)) {D : ℝ} (hD : 0 < D)
    (hmass : (M : ℝ) * d ≤ ((d : ℝ) * S.card / 8) * D)
    (hloss : 4 * (N + 1) ≤ 4 * M + d * S.card)
    (hbox : 15 / 16 * (d : ℝ) * S.card ≤ ((rowSliceOutNeighbours S x).image (P.box a)).card) :
    (d : ℝ) * S.card / 2 ≤
      ((P.uniquePairs a x S \ matrixHeavyRows (visible a x)ᴴ D).card : ℝ) := by
  have hheavy := (matrix_heavy_rows_threshold_mass_le (visible a x)ᴴ D).trans
    ((adjoint_total a x).trans hmass)
  have hh := le_of_mul_le_mul_right hheavy hD
  have hu := P.unique_pairs_count a x S
  have hq := singleBoxes_bound x S (P.box a)
  have hfin := Finset.card_le_card
    (show P.uniquePairs a x S ⊆
      (P.uniquePairs a x S \ matrixHeavyRows (visible a x)ᴴ D) ∪ matrixHeavyRows (visible a x)ᴴ D by
      intro j hj
      by_cases hj' : j ∈ matrixHeavyRows (visible a x)ᴴ D
      · exact Finset.mem_union_right _ hj'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,hj'⟩))
  have hlast := hfin.trans (Finset.card_union_le _ _)
  have hnat : 8 * ((rowSliceOutNeighbours S x).image (P.box a)).card ≤
      5 * d * S.card + 4 * (P.uniquePairs a x S \ matrixHeavyRows (visible a x)ᴴ D).card +
        4 * (matrixHeavyRows (visible a x)ᴴ D).card := by
    rw [mul_assoc 5]
    omega
  have hr : 8 * (((rowSliceOutNeighbours S x).image (P.box a)).card : ℝ) ≤
      5 * (d : ℝ) * S.card + 4 * (P.uniquePairs a x S \ matrixHeavyRows (visible a x)ᴴ D).card +
        4 * (matrixHeavyRows (visible a x)ᴴ D).card := by exact_mod_cast hnat
  linarith

end Pairing

end Divergent

end CircularLaw
