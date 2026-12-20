import CircularLaw.RegularizationLaw
import CircularLaw.LossAbsolute
import CircularLaw.LossLower

/-!
# Sharp regularization scales and the full logarithmic tail
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

open LogLoss

/-- Sharp scale criterion for variance normalization. -/
theorem regularization_loss_iff (d : ℕ → ℕ)
    (hd : Tendsto (fun n => min (d n) (n-d n)) atTop atTop) (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (normalizedMatrix x - z • 1).det = 0 ∨
        ε < regularizationLoss (normalizedMatrix x - z • 1) (η n))) atTop (𝓝 0)) ↔
      Tendsto η atTop (𝓝 0) := by
  refine ⟨necessary (budget_pos z) ?_ ?_,fun hη =>
    regularization_loss_limit d hd z hz η hη⟩
  · filter_upwards [hd.eventually_gt_atTop 0] with n hn
    letI := rowSlice_nonempty (by omega : d n ≤ n)
    infer_instance
  · filter_upwards [hd.eventually_ge_atTop 2] with n hn x
    exact full_moment x (by omega) (by omega) z

/-- The full absolute logarithmic tail, including singularity as a failure,
for the variance-normalized shifted singular values. -/
theorem singular_log_uniform_integrability (d : ℕ → ℕ)
    (hd : Tendsto (fun n => min (d n) (n-d n)) atTop atTop) (z : ℂ) (hz : z ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
        (normalizedMatrix x - z • 1).det = 0 ∨
        ε < absTail (normalizedMatrix x - z • 1) T)) atTop (𝓝 0) := by
  refine (LogLoss.full_removable hd hz).absolute (K := budget z) ?_ ε hε
  filter_upwards [hd.eventually_ge_atTop 2] with n hn x
  exact full_moment x (by omega) (by omega) z

/-- Sharp scale criterion for degree normalization. -/
theorem sparse_regularization_loss_iff (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (degreeNormalizedMatrix x - z • 1).det = 0 ∨
        ε < regularizationLoss (degreeNormalizedMatrix x - z • 1) (η n))) atTop (𝓝 0)) ↔
      Tendsto η atTop (𝓝 0) := by
  refine ⟨necessary (budget_pos z) ?_ ?_,fun hη =>
    sparse_regularization_loss_limit d hd hs z hz η hη⟩
  · filter_upwards [eventually_valid_bernoulli_degrees hd hs] with n hn
    letI := rowSlice_nonempty hn.2
    infer_instance
  · filter_upwards [eventually_gt_atTop 0] with n hn x
    exact degree_moment x hn z

/-- The full absolute logarithmic tail, including singularity as a failure,
for the degree-normalized shifted singular values. -/
theorem sparse_singular_log_uniform_integrability (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) (z : ℂ) (hz : z ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
        (degreeNormalizedMatrix x - z • 1).det = 0 ∨
        ε < absTail (degreeNormalizedMatrix x - z • 1) T)) atTop (𝓝 0) := by
  refine (LogLoss.sparse_removable hd hs hz).absolute (K := budget z) ?_ ε hε
  filter_upwards [eventually_gt_atTop 0] with n hn x
  exact degree_moment x hn z

end CircularLaw
