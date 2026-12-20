import CircularLaw.RowHybridExpectation

/-!
# One-row comparison without a codimension or dimension penalty
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw.Divergent

def ridgeError (d : ℕ) (η : ℝ) : ℝ := 576 * Real.sqrt (rowLogDegree d) / η

theorem one_row_ridge_comparison {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsPositiveMatrixContraction P)
    (η : ℝ) (hη : 0 < η) (u : EuclideanSpace ℂ (Fin n))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RowSlice n d) (hX : Measurable X) (hXlaw : μ.map X = rowSliceLaw n d)
    (Y : Ω → (Fin n → Bool)) (hY : Measurable Y)
    (hYlaw : μ.map Y = bernoulliCubeLaw (Fin n) (rowBernoulliParameter n d)
      (rowBernoulliParameter_le_one (by omega) hdn)) :
    (∫ ω, |Real.log (regularizedDistance P η u (rowSliceEuclideanRow (X ω))) -
      Real.log (regularizedDistance P η u (bernoulliCubeVector (Y ω)))| ∂μ) ≤
      ridgeError d η := by
  letI := rowSliceLaw_probability hdn
  let f₀ := fun s : RowSlice n d => regularizedDistance P η u (rowSliceEuclideanRow s)
  let g₀ := fun x : Fin n → Bool => regularizedDistance P η u (bernoulliCubeVector x)
  let f := fun ω => f₀ (X ω)
  let g := fun ω => g₀ (Y ω)
  let m := regularizedDistanceMean P η u (rowBernoulliParameter n d)
    (rowBernoulliParameter_le_one (by omega) hdn)
  have hfInt : Integrable (fun ω => |f ω - m|) μ :=
    finite_law_integrable_comp hX hXlaw (fun s => |f₀ s - m|)
  have hgInt : Integrable (fun ω => |g ω - m|) μ :=
    finite_law_integrable_comp hY hYlaw (fun x => |g₀ x - m|)
  have hfMoment : (∫ ω, |f ω - m| ∂μ) ≤ 288 * Real.sqrt (rowLogDegree d) := by
    change (∫ ω, (fun s => |f₀ s - m|) (X ω) ∂μ) ≤ _
    rw [finite_law_integral_comp hX hXlaw (fun s => |f₀ s - m|)]
    exact regularizedDistance_slice_absolute_moment hd hdn hP η u
  have hgMoment : (∫ ω, |g ω - m| ∂μ) ≤ 288 * Real.sqrt (rowLogDegree d) := by
    change (∫ ω, (fun x => |g₀ x - m|) (Y ω) ∂μ) ≤ _
    rw [finite_law_integral_comp hY hYlaw (fun x => |g₀ x - m|)]
    exact regularizedDistance_bernoulli_absolute_moment hd hdn hP η u
  have hfi : Integrable (fun ω => |Real.log (f ω) - Real.log (g ω)|) μ := by
    have h₁ := finite_law_integrable_comp hX hXlaw (fun s => Real.log (f₀ s))
    have h₂ := finite_law_integrable_comp hY hYlaw (fun x => Real.log (g₀ x))
    exact (h₁.sub h₂).abs
  calc
    _ ≤ ∫ ω, (|f ω - m| + |g ω - m|) / η ∂μ := by
      apply integral_mono hfi ((hfInt.add hgInt).div_const η)
      intro ω
      refine (abs_log_sub_log_le_distance_div_lower hη
        (regularizedDistance_ge_eta hP.1 η u _) (regularizedDistance_ge_eta hP.1 η u _)).trans ?_
      apply div_le_div_of_nonneg_right _ hη.le
      rw [Pi.add_apply, abs_sub_comm (g ω) m]
      exact abs_sub_le (f ω) m (g ω)
    _ ≤ ridgeError d η := by
      rw [integral_div, integral_add hfInt hgInt]
      apply div_le_div_of_nonneg_right _ hη.le
      linarith only [hfMoment, hgMoment]

end CircularLaw.Divergent
