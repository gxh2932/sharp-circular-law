import CircularLaw.LossTail

/-!
# The aggregate regularization loss for every vanishing scale and fixed nonzero shift
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

/-- Uniformly over a fixed small interval of regularization parameters,
with variance normalization and the singular event counted as failure. -/
theorem uniform_regularization_loss (d : ℕ → ℕ)
    (hd : Tendsto (fun n => min (d n) (n-d n)) atTop atTop) (z : ℂ) (hz : z ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (normalizedMatrix x - z • 1).det = 0 ∨
        ∃ t : ℝ, |t| ≤ r ∧ ε < regularizationLoss (normalizedMatrix x - z • 1) t)) atTop (𝓝 0) :=
  (LogLoss.full_removable hd hz).uniform ε hε

/-- Every vanishing real regularization sequence works with variance normalization. -/
theorem regularization_loss_limit (d : ℕ → ℕ)
    (hd : Tendsto (fun n => min (d n) (n-d n)) atTop atTop) (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (normalizedMatrix x - z • 1).det = 0 ∨
        ε < regularizationLoss (normalizedMatrix x - z • 1) (η n))) atTop (𝓝 0) :=
  (LogLoss.full_removable hd hz).limit η hη ε hε

/-- Uniform integrability in probability at zero, with variance normalization.
The tail includes the possibility of any singular value equal to zero. -/
theorem negative_log_uniform_integrability (d : ℕ → ℕ)
    (hd : Tendsto (fun n => min (d n) (n-d n)) atTop atTop) (z : ℂ) (hz : z ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
        EmpiricalNegativeLogTailEvent (squareSingularValuesNNReal
          (normalizedMatrix x - z • 1)) T ε)) atTop (𝓝 0) :=
  (LogLoss.full_removable hd hz).tails ε hε

/-- Uniformly over a fixed small interval of regularization parameters,
with degree normalization and the singular event counted as failure. -/
theorem sparse_uniform_regularization_loss (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) (z : ℂ) (hz : z ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (degreeNormalizedMatrix x - z • 1).det = 0 ∨
        ∃ t : ℝ, |t| ≤ r ∧ ε < regularizationLoss (degreeNormalizedMatrix x - z • 1) t)) atTop (𝓝 0) :=
  (LogLoss.sparse_removable hd hs hz).uniform ε hε

/-- Every vanishing real regularization sequence works with degree normalization. -/
theorem sparse_regularization_loss_limit (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) (z : ℂ) (hz : z ≠ 0)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      (degreeNormalizedMatrix x - z • 1).det = 0 ∨
        ε < regularizationLoss (degreeNormalizedMatrix x - z • 1) (η n))) atTop (𝓝 0) :=
  (LogLoss.sparse_removable hd hs hz).limit η hη ε hε

/-- Uniform integrability in probability at zero, with degree normalization.
The tail includes the possibility of any singular value equal to zero. -/
theorem sparse_negative_log_uniform_integrability (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) (z : ℂ) (hz : z ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
        EmpiricalNegativeLogTailEvent (squareSingularValuesNNReal
          (degreeNormalizedMatrix x - z • 1)) T ε)) atTop (𝓝 0) :=
  (LogLoss.sparse_removable hd hs hz).tails ε hε

end CircularLaw
