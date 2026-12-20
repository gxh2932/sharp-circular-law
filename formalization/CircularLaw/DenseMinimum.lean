import CircularLaw.DenseSpread

/-!
# The full half-density range for fixed nonzero shifts
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {N d t : ℕ} {z : ℂ} {u δ p : ℝ}

theorem dense_omitted_bound (h : Band N d t z u δ)
    (hseed : (N : ℝ) * (45*u) ^ 2 < 1)
    {ρ : ℝ} (hr : ρ / Real.sqrt N < δ) (ht : p * N ≤ t) (i : Fin N) :
    uniformProbability (fun x : RowSliceMatrix N d =>
      sourceLeaveOneOutAlmostConstantKernelFailure z x i p ρ) ≤ spreadFailure N d 1 1 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    letI : Nonempty (RowSlice (N+1) d) := rowSlice_nonempty (by have := h.half; omega)
    let π := Equiv.swap (Fin.last N) i
    have he : π (Fin.last N) = i := Equiv.swap_apply_left _ _
    have hw := h.right π
    let F := fun x : Fin N → RowSlice (N+1) d =>
      ¬Wide (diagonalEmbeddedShift (visible π.toEmbedding x) Fin.castSuccEmb z) Set.univ 1 t (45*u) δ ((u/2)^2)
    have hw'' : uniformProbability (fun x : RowSliceMatrix (N+1) d => F (fun j => x (omitRows π j))) =
        uniformProbability F := by
      simpa only [uniformProbability] using uniformProbability_pi_embedding_restrict (omitRows π) F
    apply (uniformProbability_mono ?_).trans (hw''.le.trans hw)
    intro x hx hw'
    rw [← he] at hx
    exact omit_normal π x hseed (sq_nonneg _) hr ht hw' hx

theorem dense_minimum_bound (hr : Band N d t z u δ) (hseed : (N : ℝ) * (45*u) ^ 2 < 1)
    (hp : 0 < p) (ht : p * N ≤ t) {τ : ℝ}
    (hsmall : τ ≤ δ ^ 2 / 2) (hτ : τ ^ 2 ≤ (u/2)^2) :
    uniformProbability (fun rows : RowSliceMatrix N d =>
      squareSmallestSingularFailure (fullShiftedSliceMatrix z rows) τ) ≤ minimumError N d 1 p := by
  have hd := hr.pos
  have hsize := hr.half
  have hN := hr.pop
  have hpos := hr.final
  let ρ := δ / 2 * Real.sqrt N
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hε : ρ / Real.sqrt N = δ / 2 := mul_div_cancel_right₀ _ (by positivity)
  let E := fun i : Fin N => fun x : RowSliceMatrix N d =>
    finiteRowDistance (complexConjugateRows (fullShiftedSliceMatrix z x)) i ≤ δ / 2
  have hdist (i : Fin N) : uniformProbability (E i) ≤
      sliceSmallBallDegreeConstant p / Real.sqrt d + spreadFailure N d 1 1 := by
    have h := shifted_slice_row_distance_probability_with_proved_small_ball
      (by omega : 0 < d) hsize z i hp hρ
    rw [hε] at h
    exact h.trans (add_le_add le_rfl
      (dense_omitted_bound hr hseed (by rw [hε]; linarith : ρ / Real.sqrt N < δ) ht i))
  have hmany := many_bad_probability E hp (by omega) hdist
  have hleft := hr.conj.left
  refine (uniformProbability_mono ?_).trans
    ((uniformProbability_or_le _ _).trans (add_le_add hleft hmany))
  intro x hx
  by_cases h : Wide (fullShiftedSliceMatrix z x)ᴴ {0} 1 t (45*u) δ ((u/2)^2)
  · exact Or.inr (ht.trans (Nat.cast_le.mpr
      (wide_adjoint_many_close _ hseed hpos (show τ ≤ δ / 2 * δ by linarith) hτ h hx)))
  · rw [full_adjoint_shift] at h
    exact Or.inl h

theorem high_probability (hN : 2 ≤ N) (hb : 2 ≤ beta * N)
    (hd : alpha * N ≤ d) (hh : 2*d ≤ N) (hz : 16 * ‖z‖ ≤ d) (hl : 1 ≤ Real.log N) :
    uniformProbability (fun x : RowSliceMatrix N d =>
      squareSmallestSingularFailure (fullShiftedSliceMatrix z x) (terminalRadius N)) ≤
        minimumError N d 1 beta := by
  obtain ⟨hc,ht⟩ := cutoff hN hl
  exact dense_minimum_bound (band hN hb hd hh hz) (amplitude_small hN)
    beta_pos (wideSize_lower _) hc ht

theorem half_minimum_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) {z : ℕ → ℂ}
    (hz : ∀ᶠ n in atTop, 1 ≤ ‖z n‖ ∧ 16 * ‖z n‖ ≤ d n) :
    Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
      squareSmallestSingularFailure (fullShiftedSliceMatrix (z n) x) (terminalRadius n)))
        atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => (d n : ℝ)) atTop atTop := hn.comp hd
  have he : Tendsto (fun n => minimumError n (d n) 1 beta) atTop (𝓝 0) := by
    have hf : Tendsto (fun n => spreadFailure n (d n) 1 1) atTop (𝓝 0) := by
      simpa [spreadEnvelope, spreadFailure] using spreadEnvelope_limit hd
    have ht : Tendsto (fun n => sliceSmallBallDegreeConstant beta / Real.sqrt (d n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hc)
    simpa [minimumError] using hf.add ((ht.add hf).div_const beta)
  refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_
    (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa using (minimum_error_limit hd).max he)
  filter_upwards [eventually_ge_atTop 2, hc.eventually_ge_atTop (Real.exp 256),
    (hn.const_mul_atTop beta_pos).eventually_ge_atTop 2, hh, hz,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1] with n hn' hd' hb hh' hz' hl
  rcases le_total (d n : ℝ) (alpha * n) with hs | hs
  · exact le_max_of_le_left (terminal_probability ⟨by omega,hd',hs,by linarith⟩ hb hz'.1 hz'.2)
  · exact le_max_of_le_right (high_probability hn' hb hs hh' hz'.2 hl)

end Dense

end CircularLaw
