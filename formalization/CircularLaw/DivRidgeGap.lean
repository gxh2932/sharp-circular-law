import CircularLaw.DivRidgeLaw
import CircularLaw.RegularizedRowSingularFormula
import CircularLaw.SquareSingularDeterminant

/-!
# Bounding the change in the potential by a truncated logarithmic deficit
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def loss (L s : ℝ) := max 0 (Real.log L - Real.log s)

theorem loss_nonneg (L s : ℝ) : 0 ≤ loss L s := le_max_left _ _

theorem loss_zero {L s : ℝ} (hL : 0 < L) (h : L ≤ s) : loss L s = 0 :=
  max_eq_left (sub_nonpos.mpr (Real.log_le_log hL h))

theorem loss_eq {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    loss L s = Real.log (max L s) - Real.log s := by
  rcases le_total L s with h|h
  · rw [loss_zero hL h, max_eq_right h, sub_self]
  · rw [loss, max_eq_right (sub_nonneg.mpr (Real.log_le_log hs h)), max_eq_left h]

def delta (η s : ℝ) := (1 / 2 : ℝ) * Real.log (η ^ 2 + s ^ 2) - Real.log s

theorem delta_nonneg (η : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ delta η s := by
  have h := Real.log_le_log (sq_pos_of_pos hs) (le_add_of_nonneg_left (sq_nonneg η))
  rw [Real.log_pow] at h
  norm_num at h
  unfold delta
  linarith

theorem delta_upper {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    delta η s ≤ η / s := by
  have h := Real.log_le_log (by positivity : 0 < η^2 + s^2)
    (show η^2 + s^2 ≤ (s + η)^2 by nlinarith)
  rw [Real.log_pow] at h
  norm_num at h
  have hd := log_sub_le_distance_div_lower hs le_rfl (le_add_of_nonneg_right hη.le)
  rw [add_sub_cancel_left] at hd
  unfold delta
  linarith

theorem delta_loss {η L s : ℝ} (hη : 0 < η) (hL : 0 < L) (hs : 0 < s) :
    delta η s ≤ η / L + loss L s := by
  let u := max L s
  have hu : L ≤ u := le_max_left _ _
  have hu' : s ≤ u := le_max_right _ _
  have h := (delta_upper hη (hL.trans_le hu)).trans (div_le_div_of_nonneg_left hη.le hL hu)
  have he := Real.log_le_log (by positivity : 0 < η^2 + s^2)
    (show η^2 + s^2 ≤ η^2 + u^2 by gcongr)
  rw [loss_eq hL hs]
  unfold delta at *
  dsimp [u] at h he
  linarith

open scoped Matrix

def gap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) :=
  (regularizedRowPotential A η - Real.log ‖A.det‖) / n

def meanLoss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (L : ℝ) :=
  finiteMean fun i => loss L (orderedSquareSingularValues A i)

theorem gap_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det ≠ 0) {η : ℝ} (hη : 0 < η) :
    gap A η = finiteMean (fun i => delta η (orderedSquareSingularValues A i)) := by
  rw [gap, regularized_row_potential_eq_singular_log_sum A hη,
    square_log_norm_det_eq_singular_log_sum A hA]
  rw [← (finCongr (Fintype.card_fin n).symm).sum_comp
    (fun j => (1 / 2 : ℝ) * Real.log (η ^ 2 + orderedMatrixSingularValues A j ^ 2))]
  simp only [← Finset.sum_sub_distrib, finiteMean, Fintype.card_fin]
  rfl

theorem gap_bounds {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.det ≠ 0) {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    0 ≤ gap A η ∧ gap A η ≤ η / L + meanLoss A L := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [gap_eq hA hη]
  have h := square_singular_values_pos_of_det_ne_zero A hA
  refine ⟨finiteMean_nonneg (fun i => delta_nonneg η (h i)), ?_⟩
  have hu := finiteMean_mono (fun i => delta_loss hη hL (h i))
  rwa [finiteMean_add, finiteMean_const] at hu

end Divergent

end CircularLaw
