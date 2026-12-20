import CircularLaw.LossControl

/-!
# A fixed radius from the Bernoulli negative logarithmic tail
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

theorem raw_bad_of_tail {n : ℕ} (hn : 0 < n) {A : Square n} {c T ε : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) (hε : 0 < ε) :
    bad ((c : ℂ) • A) (c * (ε/8 * Real.exp (-T))) (ε/4) →
      EmpiricalNegativeLogTailEvent (squareSingularValuesNNReal A) T (ε/8) := by
  contrapose!
  rw [EmpiricalNegativeLogTailEvent,not_or,bad,not_or]
  rintro ⟨hz,h⟩
  have hA := (square_singular_has_zero_iff_det_zero A).not.mp hz
  have hB : ((c : ℂ) • A).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0)) hA
  refine ⟨hB,not_lt.mpr ?_⟩
  have hl : Real.log (c * Real.exp (-T)) + T ≤ Real.log c := by
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith
  have he : c * (ε/8 * Real.exp (-T)) / (c * Real.exp (-T)) = ε/8 := by field_simp
  refine (gap_bounds hn hB (by positivity) (show 0 < c * Real.exp (-T) by positivity)).2.trans ?_
  rw [he]
  linarith [(loss_le_tail hT hc hl hA).trans (le_of_not_gt h)]

theorem bernoulli_radius {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : SparseDegrees d) {z : ℂ} (hz : z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => (independentSquareComparisonLaw n (d n)).real
      {x | bad (bernoulliSquareMatrix x.2 - (z * (Real.sqrt (d n : ℝ) : ℂ)) • 1)
        (Real.sqrt (d n : ℝ) * r) (ε/4)}) atTop (𝓝 0) := by
  obtain ⟨T, hT, hTail⟩ := empirical_negative_log_UI_threshold
    (fun n => sparseBernoulliMatrixLaw n (d n)) (bernoulliSingularArray d z)
    (gaussianShiftedSingularLimit z)
    (bernoulli_shifted_weak_convergence d hd hs z)
    (bernoulli_shifted_full_log_convergence d z hd hs hz)
    (gaussian_shifted_limit_finite_logarithmic_integral z)
    (bernoulliSingularArray_second_moment_bounded d z hd hs) (show 0 < ε/8 by positivity)
  refine ⟨ε/8 * Real.exp (-T),by positivity,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hTail T le_rfl)
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [eventually_valid_bernoulli_degrees hd hs] with n h
  rw [independent_square_bernoulli_event_real h.2 (fun x =>
    bad (bernoulliSquareMatrix x - (z * (Real.sqrt (d n : ℝ) : ℂ)) • 1)
      (Real.sqrt (d n : ℝ) * (ε/8 * Real.exp (-T))) (ε/4))]
  apply measureReal_mono (h₂ := by finiteness)
  intro x hx
  simp only [Set.mem_setOf_eq,bernoulli_raw_shift_eq_sqrt_smul h.1] at hx
  exact raw_bad_of_tail (h.1.trans_le h.2) (Real.sqrt_pos.2 (by exact_mod_cast h.1)) hT.le hε hx

end LogLoss

end CircularLaw
