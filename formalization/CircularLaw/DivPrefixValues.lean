import CircularLaw.DivRidgeGap
import CircularLaw.LastIndexDegreeNormalizedSteps
import CircularLaw.GraphLeadingKernel

/-!
# Singular values and leading products indexed by natural numbers
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {m n r : ℕ}
abbrev sv (A : Matrix (Fin n) (Fin m) ℂ) (i : ℕ) := leadingKernelSingularScale i A

theorem sv_near (A : Matrix (Fin n) (Fin m) ℂ) {i : ℕ} (hi : i < n) :
    sv A i = orderedMatrixSingularValues A ⟨i, by simpa using hi⟩ :=
  leading_kernel_singular_scale_eq_next A hi

theorem sv_nonneg (A : Matrix (Fin n) (Fin m) ℂ) (i : ℕ) : 0 ≤ sv A i :=
  leading_kernel_singular_scale_nonneg A

theorem sv_antitone (A : Matrix (Fin n) (Fin m) ℂ) : Antitone (sv A) := by
  intro i j h
  by_cases hj : j < n
  · rw [sv_near A hj, sv_near A (h.trans_lt hj)]
    exact Real.sqrt_le_sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr h))
  · rw [show sv A j = 0 by simp [sv, leadingKernelSingularScale, hj]]
    exact sv_nonneg A _

theorem sv_sq (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    sv A i = orderedSquareSingularValues A i := sv_near A i.isLt

theorem sv_adj (A : Matrix (Fin n) (Fin m) ℂ) {i : ℕ} (hi : i < n) (hi' : i < m) :
    sv A i = sv Aᴴ i := by
  rw [sv_near A hi, sv_near Aᴴ hi']
  exact ordered_matrix_singular_values_conjTranspose A _ _ rfl

theorem sv_row (B : Matrix (Fin (n+1)) (Fin m) ℂ) {i : ℕ} (hi : i < n) :
    sv (B.submatrix Fin.castSucc id) i ≤ sv B i := by
  rw [sv_near _ hi, sv_near B (by omega : i < n+1)]
  exact last_row_singular_value_le B _ _ rfl

theorem sv_leading (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) (i : Fin r) :
    sv A i = orderedMatrixSingularValues A (leadingSingularIndex hr i) :=
  sv_near A (i.isLt.trans_le hr)

theorem log_prefix (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) :
    leadingRowLogPrefix A hr = ∑ i ∈ Finset.range r, -Real.log (sv A i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [sv_leading A hr i]

def Active (A : Matrix (Fin n) (Fin m) ℂ) (r : ℕ) := ∀ i < r, 0 < sv A i

theorem active_iff (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) :
    Active A r ↔ 0 < leadingRowSingularProduct A hr := by
  constructor
  · intro h
    apply Finset.prod_pos
    intro i _
    rw [← sv_leading A hr i]
    exact h i i.isLt
  · intro h i hi
    have ht := Finset.prod_ne_zero_iff.mp (show leadingRowSingularProduct A hr ≠ 0 from h.ne')
    have hu := ht (⟨i, hi⟩ : Fin r) (Finset.mem_univ _)
    rw [← sv_leading] at hu
    exact lt_of_le_of_ne (sv_nonneg A i) (Ne.symm hu)

theorem Active.row {B : Matrix (Fin (n+1)) (Fin m) ℂ} (hr : r ≤ n)
    (h : Active (B.submatrix Fin.castSucc id) r) : Active B r :=
  fun i hi => (h i hi).trans_le (sv_row B (hi.trans_le hr))

theorem Active.adj {A : Matrix (Fin n) (Fin m) ℂ} (hr : r ≤ n) (hr' : r ≤ m)
    (h : Active A r) : Active Aᴴ r := by
  intro i hi
  rw [← sv_adj A (hi.trans_le hr) (hi.trans_le hr')]
  exact h i hi

end Divergent

end CircularLaw
