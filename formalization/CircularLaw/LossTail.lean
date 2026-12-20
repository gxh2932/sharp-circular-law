import CircularLaw.LossFormula

/-!
# Uniform control of the negative logarithms of all small singular values
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

variable {n : ℕ} {A : Square n} {r T ε : ℝ}

theorem delta_dominates (hr : 0 < r) (hT : 1 + 2*|Real.log r| ≤ T)
    {s : ℝ} (hs : 0 < s) :
    (if T < max (-Real.log s) 0 then max (-Real.log s) 0 else 0) ≤ 2 * delta r s := by
  have hp : 0 < T := by linarith [abs_nonneg (Real.log r)]
  split_ifs with h
  · have hh : T < -Real.log s := (lt_max_iff.mp h).resolve_right hp.not_gt
    rw [max_eq_left (hp.trans hh).le]
    have hl := Real.log_le_log (sq_pos_of_pos hr) (le_add_of_nonneg_right (sq_nonneg s))
    rw [Real.log_pow] at hl
    norm_num at hl
    unfold delta
    linarith [neg_le_abs (Real.log r)]
  · exact mul_nonneg (by norm_num) (delta_nonneg r hs)

theorem tail_event (hr : 0 < r) (hT : 1 + 2*|Real.log r| ≤ T)
    (h : EmpiricalNegativeLogTailEvent (squareSingularValuesNNReal A) T ε) :
    bad A r (ε/2) := by
  by_cases hz : A.det = 0
  · exact Or.inl hz
  have hl := h.resolve_left ((square_singular_has_zero_iff_det_zero A).not.mpr hz)
  have hu : empiricalNegativeLogTail (squareSingularValuesNNReal A) T ≤ 2 * gap A r := by
    rw [gap_eq hz hr,← finiteMean_const_mul]
    exact finiteMean_mono fun i =>
      delta_dominates hr hT (square_singular_values_pos_of_det_ne_zero A hz i)
  right
  linarith

theorem Removable.tails {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {X : ∀ n, Ω n → Square n} (h : Removable X) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => uniformProbability (fun x =>
        EmpiricalNegativeLogTailEvent (squareSingularValuesNNReal (X n x)) T ε)) atTop (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := h (ε/2) (by positivity)
  refine ⟨1+2*|Real.log r|,by positivity,fun _ hT => ?_⟩
  exact squeeze_zero (fun _ => uniformProbability_nonneg _)
    (fun _ => uniformProbability_mono (fun _ => tail_event hr hT)) ht

end LogLoss

end CircularLaw
