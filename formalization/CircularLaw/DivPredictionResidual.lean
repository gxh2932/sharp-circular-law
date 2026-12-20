import CircularLaw.DivSwitching
import CircularLaw.GraphNearKernelGap

/-!
# Testing residuals by predicting switches
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [AddCommGroup E] [Module ℝ E]
  [Module.Finite ℝ E]

/-- A false bit leaves the baseline output alone. A true bit moves it by
at least eight tolerances. If the realized residual is small, the bit is
then determined by four strict linear tests on the baseline. -/
theorem predict_bit {b : Bool} {w x y : ℂ} {u : ℝ}
    (hu : 0 < u) (hy : ‖y‖ ≤ u) (he : ‖y-x‖ ≤ u)
    (hs : if b then 8*u ≤ ‖w-x‖ else w = x) :
    b = decide (Outside (2*u) w) := by
  have hx : ‖x‖ ≤ 2*u := by
    have h := norm_sub_le y (y-x)
    rw [sub_sub_cancel] at h
    linarith
  cases b
  · simp only [Bool.false_eq_true, if_false] at hs
    have h : ¬Outside (2*u) w := fun hw => hw.norm.not_ge (hs.symm ▸ hx)
    simp [h]
  · simp only [if_true] at hs
    have h : Outside (2*u) w := by
      by_contra hn
      linarith [norm_sub_le w x, norm_le_of_inside hn]
    simp [h]

theorem residual_prediction (A : (ι → Bool) → Prop) (I : Finset ι)
    (f : ι → E →ₗ[ℝ] ℂ) {u m r L : ℝ}
    (hu : 0 < u) (hI : m ≤ I.card) (hL : 0 ≤ L)
    (h : ∀ ω, A ω → ∃ (v : E) (x : ι → ℂ) (y : EuclideanSpace ℂ ι),
      ‖y‖ ^ 2 ≤ r * u ^ 2 ∧
      ∀ i ∈ I, ‖y i - x i‖ ≤ u ∧ (if ω i then 8*u ≤ ‖f i v - x i‖ else f i v = x i)) :
    uniformProbability A ≤ Real.exp
      (4 * Real.exp (-L) * I.card + L * Module.finrank ℝ E +
        (Real.exp (-L) * I.card + L * r) - (m-r) * Real.log 2) := by
  let F := boxPatterns I f (2*u)
  let b := fun (T : Finset ι) (i : ι) => decide (i ∈ T)
  have hp := prediction_bound F I (fun _ => I) b (box_bound I f (2*u) hL) hL (m := m) (r := r)
  refine (uniformProbability_mono ?_).trans hp
  intro ω hω
  obtain ⟨v, x, y, hy, hbits⟩ := h ω hω
  let T := I.filter fun i => Outside (2*u) (f i v)
  refine ⟨T, mem_boxPatterns I f (2*u) v, Finset.Subset.refl I, hI, ?_⟩
  have hsub : I.filter (fun i => ω i ≠ b T i) ⊆ coordinateSpreadSet y u := by
    intro i hi
    obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hi
    simp only [coordinateSpreadSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hu'
    have hh := predict_bit hu hu'.le (hbits i hi).1 (hbits i hi).2
    apply hne
    simpa [b, T, hi] using hh
  have hcard := (coordinate_spread_set_energy_lower y hu.le).trans hy
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (le_of_mul_le_mul_right hcard (by positivity))

end Divergent

end CircularLaw
