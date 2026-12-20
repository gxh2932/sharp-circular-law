import CircularLaw.BernoulliGreedyMinorUpperLimit
import CircularLaw.BernoulliGaussianWeakTransfer
import CircularLaw.GaussianShiftedLimitProperties
import CircularLaw.EmpiricalNegativeLogUI
import CircularLaw.BernoulliLogDeterminant

/-!
The fixed-cutoff statement needed in sections 9 and 10, checked without
importing the sharp criterion or any of the regularization theorems.
-/
noncomputable section
open Classical Filter MeasureTheory CircularLaw
open scoped Topology BigOperators NNReal Matrix

namespace BernoulliAudit

theorem fixed_threshold (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0))
    (z : ℂ) (hz : z ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => (sparseBernoulliMatrixLaw n (d n)).real
        {x | let B := (Real.sqrt (d n : ℝ) : ℂ)⁻¹ • bernoulliSquareMatrix x - z • 1
             B.det = 0 ∨ ε < (∑ j : Fin n,
               let s : ℝ := squareSingularValuesNNReal B j
               if T < -Real.log s then -Real.log s else 0) / n}) atTop (𝓝 0) := by
  obtain ⟨t,ht,hl⟩ := empirical_negative_log_UI_threshold
    (fun n => sparseBernoulliMatrixLaw n (d n)) (bernoulliSingularArray d z)
    (gaussianShiftedSingularLimit z)
    (bernoulli_shifted_weak_convergence d hd hs z)
    (bernoulli_shifted_full_log_convergence d z hd hs hz)
    (gaussian_shifted_limit_finite_logarithmic_integral z)
    (bernoulliSingularArray_second_moment_bounded d z hd hs) hε
  refine ⟨t,ht,fun T hT => (hl T hT).congr' ?_⟩
  have pos := ht.trans_le hT
  have term (s : ℝ≥0) :
      (if T < hermitizationNegativeLog s then hermitizationNegativeLog s else 0) =
      (if T < -Real.log (s : ℝ) then -Real.log (s : ℝ) else 0) := by
    unfold hermitizationNegativeLog
    by_cases h : T < -Real.log (s : ℝ)
    · rw [max_eq_left (pos.trans h).le]
    · rw [if_neg (not_lt.mpr (max_le (not_lt.mp h) pos.le)), if_neg h]
  filter_upwards with n
  simp only [EmpiricalNegativeLogTailEvent,bernoulli_empirical_zero_iff_det_zero,
    empiricalNegativeLogTail,empiricalNonnegativeMean,finiteMean,Fintype.card_fin,term]
  rfl

#print axioms fixed_threshold
end BernoulliAudit
