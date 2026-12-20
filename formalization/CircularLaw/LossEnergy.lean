import CircularLaw.LossFormula

/-!
# First moments after a single constant-entry perturbation
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

variable {n d : ℕ}

def scale (z : ℂ) := 4 + 2 * ‖z‖^2
def budget (z : ℂ) := 1 + 2 * scale z

theorem scale_one (z : ℂ) : 1 ≤ scale z := by unfold scale; nlinarith [sq_nonneg ‖z‖]
theorem budget_pos (z : ℂ) : 0 < budget z := by unfold budget scale; positivity

theorem sum_bound (V : Square n) :
    ∑ i, orderedSquareSingularValues V i ≤ n + squareMatrixEnergy V := by
  calc
    _ ≤ ∑ i, (1 + orderedSquareSingularValues V i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (orderedSquareSingularValues V i - 1)]
    _ = _ := by simp [Finset.sum_add_distrib,square_singular_values_sum_sq]

theorem rank_one_sum (V : Square (n+1)) (c : ℂ) :
    ∑ i, orderedSquareSingularValues (V + constantEntryMatrix (n+1) c) i ≤
      orderedSquareSingularValues (V + constantEntryMatrix (n+1) c) 0 +
      ∑ i, orderedSquareSingularValues V i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (orderedSquareSingularValues V)]
  refine add_le_add le_rfl ((Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right
    (orderedSquareSingularValues_nonneg V _)))
  exact fun i _ => constant_entry_perturbation_singular_value_le V c i.castSucc i.succ rfl

theorem moment_bound (A V : Square n) (c : ℂ) (he : A = V + constantEntryMatrix n c)
    (hn : 0 < n) {K : ℝ} (hk : 1 ≤ K) (ht : squareMatrixEnergy A ≤ K * (n : ℝ)^2)
    (hv : squareMatrixEnergy V ≤ K * n) :
    finiteMean (orderedSquareSingularValues A) ≤ 1+2*K := by
  rw [finiteMean,Fintype.card_fin,div_le_iff₀ (by positivity)]
  cases n with
  | zero => omega
  | succ n =>
    have h1 : orderedSquareSingularValues A 0 ^ 2 ≤ squareMatrixEnergy A := by
      rw [← square_singular_values_sum_sq]
      exact Finset.single_le_sum (f := fun i => orderedSquareSingularValues A i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
    have h2 : orderedSquareSingularValues A 0 ≤ K * (↑(n+1) : ℝ) := by
      apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by positivity))
      rw [mul_pow]
      exact (h1.trans ht).trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    have hr := rank_one_sum V c
    rw [← he] at hr
    exact hr.trans ((add_le_add h2 (sum_bound V)).trans (by linarith))

theorem degree_moment (x : RowSliceMatrix n d) (hn : 0 < n) (z : ℂ) :
    finiteMean (orderedSquareSingularValues (degreeNormalizedMatrix x - z • 1)) ≤ budget z := by
  rw [finiteMean,Fintype.card_fin,div_le_iff₀ (by positivity)]
  refine (sum_bound _).trans ?_
  have h1 := squareMatrixEnergy_shift_le (degreeNormalizedMatrix x) z
  have h2 := degree_normalized_row_slice_energy_le x
  unfold budget scale
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖z‖)]

end LogLoss

end CircularLaw
