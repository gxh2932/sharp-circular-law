import CircularLaw.DivBulk
import CircularLaw.IndependentBernoulliLogTails

/-!
# Uniform removal of the full ridge under a single mean loss bound
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

theorem gap_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (A : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℂ)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hZ : Tendsto (fun n => (μ n).real {x | (A n x).det = 0}) atTop (𝓝 0))
    (hL : VaryingConvergesInProbability μ (fun n x => meanLoss (A n x) (bulk (d n))) 0) :
    VaryingConvergesInProbability μ (fun n x => gap (A n x) (ridge (d n))) 0 := by
  intro ε hε
  have he := hZ.add (hL (ε / 2) (by positivity))
  rw [zero_add] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [hd.eventually_gt_atTop 0, eventually_gt_atTop 0,
    (ratio_limit hd).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with n hd' hn hR
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro x hx
  by_cases hz : (A n x).det = 0
  · exact Or.inl hz
  right
  obtain ⟨ha,hb⟩ := gap_bounds hn hz (ridge_pos hd') (bulk_pos hd')
  simp only [Set.mem_setOf_eq, sub_zero, abs_of_nonneg ha] at hx ⊢
  exact lt_of_lt_of_le (by linarith : ε / 2 < meanLoss (A n x) (bulk (d n))) (le_abs_self _)

theorem bernoulli_meanLoss_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : SparseDegrees d) {z : ℂ} (hz : z ≠ 0) :
    VaryingConvergesInProbability (fun n => sparseBernoulliMatrixLaw n (d n))
      (fun n x => meanLoss (bernoulliSquareMatrix x -
        (z * (Real.sqrt (d n : ℝ) : ℂ)) • 1) (bulk (d n))) 0 := by
  intro ε hε
  obtain ⟨T, hT, hTail⟩ := empirical_negative_log_UI_threshold
    (fun n => sparseBernoulliMatrixLaw n (d n)) (bernoulliSingularArray d z)
    (gaussianShiftedSingularLimit z)
    (bernoulli_shifted_weak_convergence d hd hs z)
    (bernoulli_shifted_full_log_convergence d z hd hs hz)
    (gaussian_shifted_limit_finite_logarithmic_integral z)
    (bernoulliSingularArray_second_moment_bounded d z hd hs) hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hTail T le_rfl)
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [hd.eventually_gt_atTop 0, bulk_threshold hd T] with n hd' ht
  apply measureReal_mono (h₂ := by finiteness)
  intro x hx
  by_cases h : empiricalHasZero (bernoulliSingularArray d z n x)
  · exact Or.inl h
  right
  have h0 : ∀ A : Matrix (Fin n) (Fin n) ℂ, 0 ≤ meanLoss A (bulk (d n)) :=
    fun _ => finiteMean_nonneg fun _ => loss_nonneg _ _
  simp only [Set.mem_setOf_eq, sub_zero, abs_of_nonneg (h0 _)] at hx
  exact hx.trans_le (bernoulli_meanLoss_le hd' z x hT.le ht h)

end Divergent

end CircularLaw
