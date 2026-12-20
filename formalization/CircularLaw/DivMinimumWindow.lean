import CircularLaw.DivMinimumTransfer

/-!
# An explicit minimum-singular-value estimate in the small-degree window
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {N d s t : ℕ} {z : ℂ} {a u δ b L D p : ℝ}

theorem omitted_kernel_probability (h : Window N (N-1) d 1 s t z a u δ b L D)
    (hseed : (N : ℝ) * a ^ 2 < 1) (hb : 0 ≤ b)
    {ρ : ℝ} (hr : ρ / Real.sqrt N < δ) (ht : p * N ≤ t) (i : Fin N) :
    uniformProbability (fun x : RowSliceMatrix N d =>
      sourceLeaveOneOutAlmostConstantKernelFailure z x i p ρ) ≤ spreadFailure N d 1 s := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    letI : Nonempty (RowSlice (N+1) d) := rowSlice_nonempty h.degree
    let π := Equiv.swap (Fin.last N) i
    have he : π (Fin.last N) = i := Equiv.swap_apply_left _ _
    have hw := wide_right_rect (M := N) h π.toEmbedding
    let F := fun x : Fin N → RowSlice (N+1) d =>
      ¬Wide (diagonalEmbeddedShift (visible π.toEmbedding x) Fin.castSuccEmb z) Set.univ 1 t a δ b
    have hw'' : uniformProbability (fun x : RowSliceMatrix (N+1) d => F (fun j => x (omitRows π j))) =
        uniformProbability F := by
      simpa only [uniformProbability] using uniformProbability_pi_embedding_restrict (omitRows π) F
    apply (uniformProbability_mono ?_).trans (hw''.le.trans hw)
    intro x hx hw'
    rw [← he] at hx
    exact omit_normal π x hseed hb hr ht hw' hx

def minimumError (N d s : ℕ) (p : ℝ) :=
  spreadFailure N d 1 s + (sliceSmallBallDegreeConstant p / Real.sqrt d +
    spreadFailure N d 1 s) / p

theorem minimum_probability (hr : Window N (N-1) d 1 s t z a u δ b L D)
    (hl : Window N N d 1 s t (star z) a u δ b L D)
    (hsize : 2*d ≤ N) (hseed : (N : ℝ) * a ^ 2 < 1)
    (hp : 0 < p) (ht : p * N ≤ t) {τ : ℝ}
    (hsmall : τ ≤ δ ^ 2 / 2) (hτ : τ ^ 2 ≤ b) :
    uniformProbability (fun rows : RowSliceMatrix N d =>
      squareSmallestSingularFailure (fullShiftedSliceMatrix z rows) τ) ≤ minimumError N d s p := by
  have hd := hr.hd
  have hN := hr.population
  have hpos := hr.final
  let ρ := δ / 2 * Real.sqrt N
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hε : ρ / Real.sqrt N = δ / 2 := mul_div_cancel_right₀ _ (by positivity)
  have hb : 0 ≤ b := (sq_nonneg _).trans hτ
  let E := fun i : Fin N => fun x : RowSliceMatrix N d =>
    finiteRowDistance (complexConjugateRows (fullShiftedSliceMatrix z x)) i ≤ δ / 2
  have hdist (i : Fin N) : uniformProbability (E i) ≤
      sliceSmallBallDegreeConstant p / Real.sqrt d + spreadFailure N d 1 s := by
    have h := shifted_slice_row_distance_probability_with_proved_small_ball
      (by omega : 0 < d) hsize z i hp hρ
    rw [hε] at h
    exact h.trans (add_le_add le_rfl
      (omitted_kernel_probability hr hseed hb (by rw [hε]; linarith : ρ / Real.sqrt N < δ) ht i))
  have hmany := many_bad_probability E hp (by omega) hdist
  have hleft := wide_left hl (Function.Embedding.refl (Fin N))
  refine (uniformProbability_mono ?_).trans
    ((uniformProbability_or_le _ _).trans (add_le_add hleft hmany))
  intro x hx
  by_cases h : Wide (fullShiftedSliceMatrix z x)ᴴ {0} 1 t a δ b
  · exact Or.inr (ht.trans (Nat.cast_le.mpr
      (wide_adjoint_many_close _ hseed hpos (show τ ≤ δ / 2 * δ by linarith) hτ h hx)))
  · rw [full_adjoint_shift] at h
    exact Or.inl h

end Divergent

end CircularLaw
