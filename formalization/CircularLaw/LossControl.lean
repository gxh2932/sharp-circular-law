import CircularLaw.SharpCriterion

/-!
# Fixed-radius control of the full regularization error
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def bad {n : ℕ} (A : Square n) (r ε : ℝ) : Prop :=
  A.det = 0 ∨ ε < gap A r

/-- First choose the allowed error, then a fixed positive radius that works
as the dimension tends to infinity. -/
def Removable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (A : ∀ n, Ω n → Square n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    Tendsto (fun n => uniformProbability (fun x => bad (A n x) r ε)) atTop (𝓝 0)

variable {n : ℕ} {A B : Square n} {r t ε : ℝ}

theorem delta_mono (hs : 0 < t) {a b : ℝ} (h : a^2 ≤ b^2) :
    delta a t ≤ delta b t := by
  unfold delta
  gcongr

theorem bad_mono (hr : 0 < r) (ht : r ≤ t) : bad A r ε → bad A t ε := by
  by_cases hz : A.det = 0
  · exact fun _ => Or.inl hz
  simp only [bad,hz,false_or,gap_eq hz hr,gap_eq hz (hr.trans_le ht)]
  exact fun h => h.trans_le (finiteMean_mono fun i =>
    delta_mono (square_singular_values_pos_of_det_ne_zero A hz i)
      (pow_le_pow_left₀ hr.le ht 2))

theorem gap_compare
    (h : ¬bad B r (ε/4))
    (ha : A.det ≠ 0)
    (hreg : |(regularizedRowPotential A r - regularizedRowPotential B r) / n| ≤ ε/4)
    (hdet : |(Real.log ‖A.det‖ - Real.log ‖B.det‖)/n| ≤ ε/4) :
    ¬ bad A r ε := by
  have hb : gap B r ≤ ε/4 := le_of_not_gt (fun he => h (Or.inr he))
  have hp : 0 ≤ ε/4 := (abs_nonneg _).trans hreg
  rw [bad,not_or]
  refine ⟨ha,not_lt.mpr ?_⟩
  unfold gap at *
  simp only [sub_div] at hb hreg hdet ⊢
  linarith [(le_abs_self _).trans hreg, (neg_le_abs _).trans hdet]

theorem loss_le_tail {L T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (h : Real.log L + T ≤ Real.log c) (hz : A.det ≠ 0) :
    meanLoss ((c : ℂ) • A) L ≤ empiricalNegativeLogTail (squareSingularValuesNNReal A) T := by
  apply finiteMean_mono
  intro i
  rw [ordered_square_singular_smul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hc.le]
  exact scaled_loss_tail hT hc h (s := squareSingularValuesNNReal A i)
    (square_singular_values_pos_of_det_ne_zero _ hz i)

theorem normalized_shift {d : ℕ} (x : RowSliceMatrix n d) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    scaled c x - z • 1 = (c : ℂ)⁻¹ • fullShiftedSliceMatrix (z * (c : ℂ)) x := by
  unfold scaled fullShiftedSliceMatrix
  rw [smul_sub,mul_comm z,mul_smul,inv_smul_smul₀ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0)]

end LogLoss

end CircularLaw
