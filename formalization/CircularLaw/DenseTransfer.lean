import CircularLaw.DenseLoss

/-!
# Transfer of logarithmic potentials by exact uniform product coupling
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

def UniformLimit {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (f : ∀ n, Ω n → ℝ) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability
    (fun x => ε < |f n x - b|)) atTop (𝓝 0)

theorem transfer {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {f g : ∀ n, Ω n → ℝ} {b : ℝ}
    (h : UniformLimit g b)
    (he : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability
      (fun x => ε < |f n x - g n x|)) atTop (𝓝 0)) : UniformLimit f b := by
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  have hh := (he _ hp).add (h _ hp)
  rw [add_zero] at hh
  refine squeeze_zero (fun _ => uniformProbability_nonneg _) (fun n => ?_) hh
  refine le_trans (uniformProbability_mono ?_) (uniformProbability_or_le _ _)
  intro x hx
  by_contra! hb
  linarith [abs_sub_le (f n x) (g n x) b]

variable {n d a : ℕ}

def splitRows (n d a : ℕ) : Sample n d a ≃ RowSliceMatrix n d × RowSliceMatrix n a where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun y := fun i => (y.1 i, y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem first_marginal (ha : a ≤ n) (E : RowSliceMatrix n d → Prop) :
    uniformProbability (fun x : Sample n d a => E (fun i => (x i).1)) = uniformProbability E := by
  letI : Nonempty (RowSlice n a) := rowSlice_nonempty ha
  refine (uniformProbability_reindex (splitRows n d a) (fun y => E y.1)).trans ?_
  rw [← finiteMean_indicator, ← finiteMean_indicator E]
  exact finiteMean_fst (fun x => if E x then (1 : ℝ) else 0)

theorem second_marginal (hd : d ≤ n) (E : RowSliceMatrix n a → Prop) :
    uniformProbability (fun x : Sample n d a => E (fun i => (x i).2)) = uniformProbability E := by
  letI : Nonempty (RowSlice n d) := rowSlice_nonempty hd
  refine (uniformProbability_reindex (splitRows n d a) (fun y => E y.2)).trans ?_
  rw [← finiteMean_indicator, ← finiteMean_indicator E]
  exact finiteMean_snd (fun x => if E x then (1 : ℝ) else 0)

/-- No density lower bound other than divergence enters this comparison
with the independent Bernoulli logarithmic limit. -/
theorem degree_log_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    {z : ℂ} (hz : z ≠ 0) :
    VaryingConvergesInProbability (fun n => rowSliceMatrixLaw n (d n))
      (fun _ x => normalizedLogDeterminant (degreeNormalizedMatrix x) z)
      (circularLogPotential z) := by
  have hh : ∀ᶠ n in atTop, 2*d n ≤ n := by
    unfold SparseDegrees at hs
    filter_upwards [eventually_gt_atTop 0, hs.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1/2))] with n hn h
    have h' := (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp h
    exact_mod_cast (show 2 * (d n : ℝ) ≤ n by linarith)
  apply row_slice_log_determinant_converges_of_independent_comparison d hd hs z hz
  exact independent_normalized_log_det_comparison_of_raw_and_zero_probability d hd hs z
    (paired_zeros hd hs hz) (raw_limit hd hs hz (slice_tail hd hh hz))

theorem reference_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) {z : ℂ} (hz : z ≠ 0) :
    UniformLimit (Ω := fun n => RowSliceMatrix n (anchor d n))
      (fun n x => normalizedLogDeterminant (scaled (Real.sqrt (anchor d n)) x) z)
      (circularLogPotential z) := by
  have hh := degree_log_limit (anchor_diverges hd) (anchor_sparse d) hz
  intro ε hε
  refine (hh ε hε).congr' (Eventually.of_forall fun n => ?_)
  exact finiteUniformMeasure_real _

theorem ref_potential_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) {z : ℂ} (hz : z ≠ 0) :
    UniformLimit (Ω := fun n => RowSliceMatrix n (anchor d n))
      (fun n x => potential z (level (d n)) (Real.sqrt (anchor d n)) x / n)
      (circularLogPotential z) :=
  transfer (reference_limit hd hz) (fun _ hε =>
    gap_limit (anchor_diverges hd) (anchor_half hh) (sqrt_normalizer _) hz
      (Eventually.of_forall fun _ => min_le_left _ _) hε)

end Dense

end CircularLaw
