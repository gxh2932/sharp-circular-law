import CircularLaw.DivDeficit
import CircularLaw.HybridRowReindex

/-!
# Upper bounds for a regularized prefix during matrix insertion
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {n m r : ℕ} {η : ℝ}

def softPrefix (A : Matrix (Fin n) (Fin m) ℂ) (r : ℕ) (η : ℝ) :=
  ∑ i ∈ Finset.range r, soft η (sv A i)

theorem deficit_eq (A : Matrix (Fin n) (Fin m) ℂ) (hr : r ≤ n) :
    deficit A r η = softPrefix A r η + leadingRowLogPrefix A hr := by
  rw [log_prefix, deficit, softPrefix, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← sub_eq_add_neg]; rfl

theorem softPrefix_full (A : Matrix (Fin n) (Fin m) ℂ) (hη : 0 < η) :
    softPrefix A n η = regularizedRowPotential A η := by
  rw [regularized_row_potential_eq_singular_log_sum A hη,
    ← (finCongr (Fintype.card_fin n).symm).sum_comp
      (fun j => (1 / 2 : ℝ) * Real.log (η ^ 2 + orderedMatrixSingularValues A j ^ 2)),
    softPrefix, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [sv_near A i.isLt]
  rfl

theorem softPrefix_diff (B : Matrix (Fin (n+1)) (Fin m) ℂ) (hr : r ≤ n) (hη : 0 < η) :
    softPrefix B r η - softPrefix (B.submatrix Fin.castSucc id) r η ≤
      regularizedRowPotential B η - regularizedRowPotential (B.submatrix Fin.castSucc id) η -
        Real.log η := by
  rw [← softPrefix_full _ hη, ← softPrefix_full _ hη]
  have h : softPrefix B r η - softPrefix (B.submatrix Fin.castSucc id) r η ≤
      softPrefix B n η - softPrefix (B.submatrix Fin.castSucc id) n η := by
    simp only [softPrefix, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
    intro i hi _
    exact sub_nonneg.mpr (soft_mono hη (sv_nonneg _ _) (sv_row B (Finset.mem_range.mp hi)))
  have he : softPrefix B (n+1) η = softPrefix B n η + soft η (sv B n) := Finset.sum_range_succ _ _
  linarith only [he, h, log_le_soft hη (sv B n)]

theorem last_row_ridge (B : Matrix (Fin (n+1)) (Fin m) ℂ) (hη : 0 < η) :
    regularizedRowPotential B η - regularizedRowPotential (B.submatrix Fin.castSucc id) η ≤
      Real.log (η + ‖lastRowVector B‖) := by
  have he : regularizedRowPotential B η =
      regularizedRowPotential (hybridInsertedRows (B.submatrix Fin.castSucc id) (lastRowVector B)) η := by
    rw [← last_row_matrix_decomposition]
    exact (regularizedRowPotential_row_submatrix B (insertedIndexToLast n) η).symm
  rw [he, regularizedRowPotential_inserted _ hη, add_sub_cancel_left]
  have hp := hybridConjugateComparisonMatrix_positive_contraction (B.submatrix Fin.castSucc id) hη
  have hb := regularizedDistance_le_euclidean_bound hp η 0 (lastRowVector B) le_rfl
  have hl := regularizedDistance_ge_eta hp.1 η 0 (lastRowVector B)
  simp only [regularizedDistance, norm_zero, add_zero] at hb hl
  apply Real.log_le_log (hη.trans_le hl)
  apply hb.trans
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (lastRowVector B)]⟩

theorem softPrefix_insert (B : Matrix (Fin (n+1)) (Fin m) ℂ) (hr : r ≤ n)
    (hη : 0 < η) (hSmall : sv B r ≤ η) :
    softPrefix B (r+1) η ≤ softPrefix (B.submatrix Fin.castSucc id) r η +
      Real.log (η + ‖lastRowVector B‖) + 1 := by
  have he : softPrefix B (r+1) η = softPrefix B r η + soft η (sv B r) := Finset.sum_range_succ _ _
  linarith only [he, softPrefix_diff B hr hη, last_row_ridge B hη, soft_small hη (sv_nonneg B r) hSmall]

end Divergent

end CircularLaw
