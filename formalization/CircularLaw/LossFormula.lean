import CircularLaw.LossFull

/-!
# From the determinant gap to the explicit singular value loss
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

/-- The singular case is recorded separately in every probabilistic conclusion. -/
def regularizationLoss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (η : ℝ) : ℝ :=
  (∑ i : Fin n, Real.log (1 + η^2 / (orderedSquareSingularValues A i)^2)) / (2*(n : ℝ))

namespace LogLoss

open Divergent Dense

variable {n : ℕ} {A : Square n} {η r ε : ℝ}

theorem scalar_loss {s : ℝ} (hs : 0 < s) (η : ℝ) :
    Real.log (1 + η^2 / s^2) = 2 * delta η s := by
  rw [show 1 + η^2/s^2 = (η^2 + s^2) / s^2 by field_simp; ring,
    Real.log_div (by positivity) (by positivity),Real.log_pow,delta]
  push_cast
  ring

theorem loss_formula (hA : A.det ≠ 0) (η : ℝ) :
    regularizationLoss A η = finiteMean (fun i => delta η (orderedSquareSingularValues A i)) := by
  unfold regularizationLoss
  simp_rw [fun i => scalar_loss (square_singular_values_pos_of_det_ne_zero A hA i) η]
  rw [← Finset.mul_sum,finiteMean,Fintype.card_fin,mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem radius_event (hr : 0 < r)
    (h : A.det = 0 ∨ ∃ t : ℝ, |t| ≤ r ∧ ε < regularizationLoss A t) : bad A r ε := by
  by_cases hA : A.det = 0
  · exact Or.inl hA
  obtain ⟨t,ht,hl⟩ := h.resolve_left hA
  right
  rw [loss_formula hA] at hl
  rw [gap_eq hA hr]
  have hsq : t^2 ≤ r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  exact hl.trans_le (finiteMean_mono fun i =>
    delta_mono (square_singular_values_pos_of_det_ne_zero A hA i) hsq)

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {X : ∀ n, Ω n → Square n}

theorem Removable.uniform (h : Removable X) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun n => uniformProbability (fun x =>
      (X n x).det = 0 ∨ ∃ t : ℝ, |t| ≤ r ∧ ε < regularizationLoss (X n x) t)) atTop (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := h ε hε
  exact ⟨r,hr,squeeze_zero (fun _ => uniformProbability_nonneg _)
    (fun _ => uniformProbability_mono (fun _ => radius_event hr)) ht⟩

theorem Removable.limit (h : Removable X) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformProbability (fun x =>
      (X n x).det = 0 ∨ ε < regularizationLoss (X n x) (η n))) atTop (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := h.uniform ε hε
  have habs : Tendsto (fun n => |η n|) atTop (𝓝 0) := by simpa only [abs_zero] using hη.abs
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_ ht
  filter_upwards [habs.eventually (ge_mem_nhds hr)] with n hn
  exact uniformProbability_mono fun _ hx => hx.imp_right fun hh => ⟨η n,hn,hh⟩

end LogLoss

end CircularLaw
