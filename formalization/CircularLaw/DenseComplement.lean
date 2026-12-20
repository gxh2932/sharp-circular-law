import CircularLaw.DenseReflection
import CircularLaw.DenseHalf
import CircularLaw.WeightedSliceLaplace

/-!
# The exact complement coupling and its finite distance bound
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

open scoped ENNReal

variable {n d : ℕ}

def complement (hd : d ≤ n) : RowSliceMatrix n d ≃ RowSliceMatrix n (n-d) :=
  Equiv.piCongrRight (fun _ => rowSliceComplementEquiv hd)

theorem complement_entries (hd : d ≤ n) (x : RowSliceMatrix n d) (i j : Fin n) :
    sliceMatrix (complement hd x) i j = 1 - sliceMatrix x i j := by
  change rowEntry (rowSliceComplementEquiv hd (x i)) j = 1 - rowEntry (x i) j
  by_cases hj : j ∈ (x i).val <;> simp [rowEntry,rowSliceComplementEquiv,hj]

theorem complement_scale (hd : d ≤ n) (hn : 0 < n) :
    bulkScaleSq n (n-d) = bulkScaleSq n d := by
  rw [bulkScaleSq,bulkScaleSq,Nat.cast_sub hd]
  field_simp
  ring

def rowRoot (n d : ℕ) := (Real.sqrt (bulkScaleSq n d) : ℂ)⁻¹ * (d : ℂ)

theorem complement_roots (hd : d ≤ n) (hn : 0 < n) (x : RowSliceMatrix n d) :
    (normalizedMatrix x).charpoly.roots + {-rowRoot n (n-d)} =
      (-(normalizedMatrix (complement hd x))).charpoly.roots + {rowRoot n d} := by
  let r := (Real.sqrt (bulkScaleSq n d) : ℂ)⁻¹
  let a := r * d / n
  let b := -(r * (n-d : ℕ)) / (n : ℂ)
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : (n : ℂ)*a = r * d := mul_div_cancel₀ _ hnn
  have hb : (n : ℂ)*b = -(r * (n-d : ℕ)) := mul_div_cancel₀ _ hnn
  have he : a - b = r := by
    unfold a b
    rw [Nat.cast_sub hd, ← sub_div, div_eq_iff hnn]
    ring
  have ht : -(rowRoot n (n-d)) = n*b := by
    rw [rowRoot, complement_scale hd hn, hb]
  rw [ht, show rowRoot n d = n*a from ha.symm]
  refine one_exchange hn _ _ a b ?_ ?_ ?_
  · intro i
    rw [ha]
    simp only [normalizedMatrix, Matrix.smul_apply, smul_eq_mul, sliceMatrix, ← Finset.mul_sum,
      row_sum]
    rfl
  · intro i
    rw [hb]
    simp only [normalizedMatrix, complement_scale hd hn, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, sliceMatrix, Finset.sum_neg_distrib, ← Finset.mul_sum, row_sum]
    rfl
  · ext i j
    simp only [normalizedMatrix, complement_scale hd hn, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, constant, complement_entries]
    change r * sliceMatrix x i j + b = -(r * (1 - sliceMatrix x i j)) + a
    rw [← he]
    ring

theorem complement_distance (hd : d ≤ n) (hn : 0 < n) (x : RowSliceMatrix n d) :
    boundedLipschitzDistance (empiricalSpectralMeasure (normalizedMatrix x)) circularMeasure ≤
      ENNReal.ofReal (2 / (n : ℝ)) +
      boundedLipschitzDistance (empiricalSpectralMeasure (normalizedMatrix (complement hd x)))
        circularMeasure := by
  have h := complement_roots hd hn x
  exact (boundedLipschitzDistance_triangle _ _ _).trans
    (add_le_add (distance_one _ _ h) (distance_neg _))

end Dense

end CircularLaw
