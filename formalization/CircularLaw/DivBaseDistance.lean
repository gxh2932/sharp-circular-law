import CircularLaw.DivBaseProjection

/-!
# Leave-one-row-out estimates in a square prefix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix
variable {N M d m : ℕ}

def sample (f : Fin M ↪ Fin N) (z : ℂ) (x : Fin M → RowSlice N d) :=
  diagonalEmbeddedShift (visible f x) (Function.Embedding.refl _) z

theorem sample_apply (f : Fin M ↪ Fin N) (z : ℂ) (x : Fin M → RowSlice N d)
    (i j : Fin M) : sample f z x i j = rowEntry (x i) (f j) - if i = j then z else 0 := by
  simp [sample, diagonalEmbeddedShift, visible]

theorem sample_full (z : ℂ) (x : RowSliceMatrix N d) :
    sample (Function.Embedding.refl _) z x = fullShiftedSliceMatrix z x := by
  ext i j
  simp [sample_apply, fullShiftedSliceMatrix, sliceMatrix, Matrix.one_apply]

theorem sample_local (f : Fin M ↪ Fin N) (z : ℂ) (x y : Fin M → RowSlice N d)
    (i : Fin M) (h : x i = y i) (j : Fin M) : sample f z x i j = sample f z y i j := by
  rw [sample_apply, sample_apply, h]

theorem sample_conjugate (f : Fin M ↪ Fin N) (z : ℂ) (x : Fin M → RowSlice N d)
    (i : Fin M) : complexConjugateRows (sample f z x) i =
      restrictVector f (rowSliceEuclideanRow (x i) + EuclideanSpace.single (f i) (-star z)) := by
  ext j
  simp [complexConjugateRows, sample_apply, restrictVector, rowSliceEuclideanRow, rowEntry,
    EuclideanSpace.single_apply, f.injective.eq_iff]
  by_cases h : i = j <;> simp [h, Ne.symm, sub_eq_add_neg]

theorem base_distance (hd : 0 < d) (hdN : d ≤ N)
    (hr : 1 ≤ baseRadius d) {r : ℕ} (hQ : 256 * baseRadius d ^ 2 ≤ rowLogComparisonQ N d r)
    (f : Fin M ↪ Fin N) (z : ℂ) (g : Fin (m+1) ↪ Fin M) (hM : r+m+1 ≤ M)
    (i : Fin (m+1)) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      finiteRowDistance (complexConjugateRows (matrixRowRestriction (sample f z x) g)) i <
      baseRadius d) ≤ baseError d := by
  letI := rowSlice_nonempty hdN
  apply probability_resample_bound (g i)
  intro x
  let v := fun j : Fin m => complexConjugateRows (sample f z x) (g (i.succAbove j))
  let V := (Submodule.span ℂ (Set.range v))ᗮ
  have hV : r + 1 ≤ Module.finrank ℂ V := by
    apply le_trans _ (finite_span_orthogonal_finrank_lower v)
    rw [Fintype.card_fin]
    omega
  refine le_trans (uniformProbability_mono ?_) (base_projection hd hdN hr hQ f V hV
    (EuclideanSpace.single (f (g i)) (-star z)))
  intro y hy
  let x' := Function.update x (g i) y
  have he : (fun j : Fin m =>
      complexConjugateRows (matrixRowRestriction (sample f z x') g) (i.succAbove j)) = v := by
    funext j
    ext l
    have hne := g.injective.ne (i.succAbove_ne j)
    change star (sample f z x' (g (i.succAbove j)) l) = star (sample f z x (g (i.succAbove j)) l)
    rw [sample_local f z x' x _ (Function.update_of_ne hne y x)]
  have he' : complexConjugateRows (matrixRowRestriction (sample f z x') g) i =
      restrictVector f (rowSliceEuclideanRow y + EuclideanSpace.single (f (g i)) (-star z)) := by
    change complexConjugateRows (sample f z x') (g i) = _
    rw [sample_conjugate, show x' (g i) = y from Function.update_self _ _ _]
  rw [finite_row_distance_eq_leave_one_out, he, he', finite_span_distance_eq_projection_norm] at hy
  exact hy

end Divergent

end CircularLaw
