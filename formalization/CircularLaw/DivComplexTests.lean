import CircularLaw.DivCoinPrediction

/-!
# Four real linear comparisons suffice for each complex coordinate
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

abbrev Axis := Bool × Bool

def axis : Axis → ℂ →ₗ[ℝ] ℝ
  | (false, false) => Complex.reLm
  | (false, true) => -Complex.reLm
  | (true, false) => Complex.imLm
  | (true, true) => -Complex.imLm

def Outside (r : ℝ) (z : ℂ) : Prop := ∃ j, r < axis j z

theorem Outside.norm {r : ℝ} {z : ℂ} (h : Outside r z) : r < ‖z‖ := by
  obtain ⟨⟨a,b⟩,hab⟩ := h
  have hr := abs_le.mp (Complex.abs_re_le_norm z)
  have hi := abs_le.mp (Complex.abs_im_le_norm z)
  cases a <;> cases b <;> simp [axis] at hab <;> linarith

theorem norm_le_of_inside {r : ℝ} {z : ℂ} (h : ¬Outside r z) : ‖z‖ ≤ 2*r := by
  have h' (a b : Bool) := le_of_not_gt (show ¬r < axis (a,b) z from fun hh => h ⟨(a,b),hh⟩)
  have h₁ := h' false false
  have h₂ := h' false true
  have h₃ := h' true false
  have h₄ := h' true true
  simp [axis] at h₁ h₂ h₃ h₄
  have hr : |z.re| ≤ r := abs_le.mpr ⟨by linarith, h₁⟩
  have hi : |z.im| ≤ r := abs_le.mpr ⟨by linarith, h₃⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

def boxPatterns (S : Finset ι) (f : ι → E →ₗ[ℝ] ℂ) (r : ℝ) : Finset (Finset ι) :=
  let A := patterns (S ×ˢ (Finset.univ : Finset Axis))
    (fun p => (axis p.2).comp (f p.1)) (fun _ => r)
  A.image (fun U => S.filter fun i => ∃ j, (i,j) ∈ U)

theorem mem_boxPatterns (S : Finset ι) (f : ι → E →ₗ[ℝ] ℂ) (r : ℝ) (x : E) :
    (S.filter fun i => Outside r (f i x)) ∈ boxPatterns S f r := by
  apply Finset.mem_image.mpr
  refine ⟨_, test_mem_patterns _ _ _ x, ?_⟩
  ext i
  by_cases hi : i ∈ S <;> simp [hi, testSet, Outside]

theorem box_bound [Module.Finite ℝ E] (S : Finset ι) (f : ι → E →ₗ[ℝ] ℂ)
    (r : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ((boxPatterns S f r).card : ℝ) ≤
      Real.exp (4 * Real.exp (-L) * S.card + L * Module.finrank ℝ E) := by
  unfold boxPatterns
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ((pattern_bound _ _ _ hL).trans_eq ?_)
  congr 1
  simp [Axis]
  ring

end Divergent

end CircularLaw
