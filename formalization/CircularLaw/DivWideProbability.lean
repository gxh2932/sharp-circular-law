import CircularLaw.DivSpreadWindow

/-!
# Simultaneous spread in either orientation of an exposed slice matrix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {M B N d k s t : ℕ} {z : ℂ} {a u δ b L D : ℝ}

def spreadFailure (N d k s : ℕ) :=
  4 * Real.exp (-(d : ℝ) * k / 16) + (((N : ℝ)⁻¹)^3 + 2 * Real.exp (-((d : ℝ)*s) / 32))

theorem Window.delta (h : Window N M d k s t z a u δ b L D) : δ ≤ u := by
  have hd : (512 : ℝ) ≤ d := by exact_mod_cast h.hd
  exact (le_mul_of_one_le_left h.final.le (show 1 ≤ D + ‖z‖ by
    linarith [h.Dlarge, norm_nonneg z])).trans h.tolerance

theorem wide_right_of_expansion (h : Window N M d k s t z a u δ b L D)
    (hMB : M ≤ B) (hBN : B ≤ N) (c : Fin B ↪ Fin N) (e : Fin M ↪ Fin B)
    (hexp : uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬MatrixUniqueExpansionBudget (visible c x) e 1 N d k s) ≤
      4 * Real.exp (-(d : ℝ) * k / 16)) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬Wide (diagonalEmbeddedShift (visible c x) e z) Set.univ k t a δ b) ≤
      spreadFailure N d k s := by
  let A := fun x : Fin M → RowSlice N d =>
    ¬MatrixUniqueExpansionBudget (visible c x) e 1 N d k s
  let B₀ := fun x : Fin M → RowSlice N d =>
    ¬MatrixColumnDegreeBudget (visible (Function.Embedding.refl _) x) 8 N d
  let C := fun x : Fin M → RowSlice N d => Fits (visible c x) e z Set.univ s t u δ
  have hn := h.population
  have hd := h.hd
  have hnear := h.near
  have htarget := h.target
  have hs := h.tilt.sizes
  have hsmall := h.hsize
  have hcol := visible_degree_failure (Function.Embedding.refl (Fin N)) (by omega : 0 < N)
    h.degree h.rows (by simp) (by exact_mod_cast (show 1 ≤ d by omega) : 1 ≤ (d : ℝ))
  rw [finiteUniformMeasure_real] at hcol
  have hfit := fits_right hn (by omega : 0 < d) h.degree (by omega) c e z
    (by omega : s + t ≤ B) (by nlinarith : 8*d*s ≤ N)
    h.switch h.final.le h.delta
    ((mul_le_mul_of_nonneg_right (add_le_add h.Dlarge le_rfl) h.final.le).trans h.tolerance) h.tilt
  refine (uniformProbability_mono ?_).trans ((uniformProbability_or_le A
    (fun x => B₀ x ∨ C x)).trans (add_le_add hexp
      ((uniformProbability_or_le B₀ C).trans (add_le_add hcol hfit))))
  intro x hx
  by_contra hno
  simp only [A, B₀, not_or, not_not] at hno
  obtain ⟨hU,hC,hF⟩ := hno
  apply hx
  intro v hv hr w hw
  have hseed := h.seed_spread hMB hBN (visible c x) e (visible_entry_norm c x)
    (visible_restrict_budget c x hC) hU v hv hr
  have hcenter := center_seed c e x v z w hd (by omega) htarget (by omega) hC hsmall h.maxLog
    h.switch h.shiftTop (by omega) hseed (hr.trans h.finalEnergy)
  exact upgrade (visible c x) e z Set.univ v hF (by omega) (by linarith [h.delta, h.switch])
    (hr.trans h.finalEnergy) w hw hcenter

theorem wide_left (h : Window N M d k s t z a u δ b L D) (c : Fin M ↪ Fin N) :
    uniformProbability (fun x : Fin M → RowSlice N d =>
      ¬Wide (diagonalEmbeddedShift (visible c x)ᴴ (Function.Embedding.refl _) z)
        {0} k t a δ b) ≤ spreadFailure N d k s := by
  have hn := h.population
  have hd := h.hd
  have hnear := h.near
  have htarget := h.target
  have hexp := visible_adjoint_expansion (by omega : 0 < N) h.rows h.seed h.degree c
    (le_rfl : (1 : ℝ) ≤ 1) h.large h.cap h.smallLoss
  have hdR : 0 < (d : ℝ) := by positivity
  have hfit := fits_left (by omega : 0 < N) h.rows (by omega : 32 ≤ d) h.degree c z
    h.expand h.scale h.pairLoss h.switch h.final.le (hdR.trans_le h.Dlarge) h.cost
    h.tolerance h.tilt
  let A := fun x : Fin M → RowSlice N d =>
    ¬MatrixUniqueExpansionBudget (visible c x)ᴴ (Function.Embedding.refl _) 1 N d k s
  let C := fun x : Fin M → RowSlice N d =>
    Fits (visible c x)ᴴ (Function.Embedding.refl _) z {0} s t u δ
  refine (uniformProbability_mono ?_).trans
    (((uniformProbability_or_le A C).trans (add_le_add hexp hfit)).trans ?_)
  · intro x hx
    by_contra hno
    simp only [A, not_or, not_not] at hno
    apply hx
    intro v hv hr w hw
    have hP (i j : Fin M) : ‖(visible c x)ᴴ i j‖ ≤ 1 := by
      rw [Matrix.conjTranspose_apply, norm_star]
      exact visible_entry_norm c x _ _
    have hseed := h.seed_spread le_rfl h.rows (visible c x)ᴴ (Function.Embedding.refl _) hP
      (visible_adjoint_column_budget c x h.rows) hno.1 v hv hr
    have hzero : w = 0 := hw
    subst w
    apply upgrade (visible c x)ᴴ (Function.Embedding.refl _) z {0} v hno.2 (by omega)
      (by linarith [h.delta,h.switch]) (hr.trans h.finalEnergy) 0 (Set.mem_singleton _)
    rw [deviations_zero]
    apply hseed.trans
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (show 9*u ≤ 45*u by linarith [h.switch]).trans (Finset.mem_filter.mp hi).2⟩
  · unfold spreadFailure
    exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
      (le_add_of_nonneg_left (by positivity))

end Divergent

end CircularLaw
