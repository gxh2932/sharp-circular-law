import CircularLaw.DenseGap

/-!
# Probability of the combined minimum and bulk exceptions
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {d : ℕ → ℕ} {c : ℕ → ℝ} {z : ℂ}

def Normalizer (d : ℕ → ℕ) (c : ℕ → ℝ) :=
  ∀ᶠ n in atTop, Real.sqrt (d n) / 2 ≤ c n ∧ c n ≤ Real.sqrt (d n)

theorem root_normalizer (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 2*d n ≤ n) : Normalizer d (fun n => bulkRoot n (d n)) := by
  filter_upwards [hd.eventually_gt_atTop 0, hh] with n h1 h2
  refine ⟨root_lower h1 le_rfl h2, Real.sqrt_le_sqrt ?_⟩
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem sqrt_normalizer (d : ℕ → ℕ) : Normalizer d (fun n => Real.sqrt (d n)) :=
  Eventually.of_forall fun n => ⟨by linarith [Real.sqrt_nonneg (d n : ℝ)], le_rfl⟩

theorem Normalizer.shift (h : Normalizer d c) (hd : Tendsto d atTop atTop) (hz : z ≠ 0) :
    ∀ᶠ n in atTop, 1 ≤ ‖z * (c n : ℂ)‖ ∧ 16 * ‖z * (c n : ℂ)‖ ≤ (d n : ℝ) := by
  have hr := Real.tendsto_sqrt_atTop.comp
    (show Tendsto (fun n => (d n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop.comp hd)
  have hp := norm_pos_iff.mpr hz
  filter_upwards [hr.eventually_ge_atTop (2 / ‖z‖), eventually_frame_shift hd hz, h]
    with n hl hb hc
  have hn : 0 ≤ c n := (by positivity : 0 ≤ Real.sqrt (d n) / 2).trans hc.1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hn] at hb ⊢
  have hh : 2 / ‖z‖ ≤ Real.sqrt (d n) := hl
  constructor
  · nlinarith [(div_le_iff₀ hp).mp hh, mul_le_mul_of_nonneg_left hc.1 hp.le]
  · exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.2 hp.le)
      (by norm_num)) hb.2

theorem anchor_normalizer (h : Normalizer d c) :
    Normalizer (anchor d) (fun n => min (c n) (Real.sqrt (anchor d n))) := by
  filter_upwards [h] with n hc
  refine ⟨le_min ?_ ?_,min_le_right _ _⟩
  · refine le_trans ?_ hc.1
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr
      (min_le_left (d n) (reference n)))) (by norm_num)
  · linarith [Real.sqrt_nonneg (anchor d n : ℝ)]

theorem ready_small (hd : Tendsto d atTop atTop) (h : Normalizer d c) (hz : z ≠ 0) :
    ∀ᶠ n in atTop, d n ≤ reference n → Ready n (d n) (z * (c n : ℂ)) := by
  have hA := anchor_diverges hd
  have hR := eventually_ready_at hA (anchor_sparse d)
    ((anchor_normalizer h).shift hA hz)
  filter_upwards [hR, anchor_first d, h] with n hn ha hc
  intro hsmall
  have hr := hn ha
  simp only [anchor, min_eq_left hsmall, min_eq_left hc.2] at hr
  exact hr

theorem quantile_bound (hd : Tendsto d atTop atTop) (hh : ∀ᶠ n in atTop, 2*d n ≤ n)
    (w : ℕ → ℂ) :
    ∀ᶠ n in atTop, uniformProbability (fun x : RowSliceMatrix n (d n) =>
      ¬Above (fullShiftedSliceMatrix (w n) x) (bulkRank n (d n)) (bulk (d n))) ≤
        (n : ℝ) * rankError n (firstRank n) := by
  filter_upwards [hd.eventually_gt_atTop 0, hh, eventually_base hd,
    firstRank_limit.eventually_ge_atTop 32] with n h1 h2 h3 h4
  have hn : 0 < n := by omega
  have hq := firstRank_le_bulkRank hn h1 (by omega)
  have ht : bulkRank n (d n) ≤ n := hermitizationDeletionCount_le_dimension h1 (by norm_num)
  have hf := base_law h1 h2 le_rfl h3 le_rfl (h4.trans hq) ht
    (Function.Embedding.refl _) (w n)
  simp only [Fail, sample_full, target, lt_self_iff_false, if_false] at hf
  exact hf.trans ((rankError_mono hn le_rfl hq).trans
    (le_mul_of_one_le_left (rankError_pos _ _).le (by exact_mod_cast hn)))

/-- All ranks needed for the mean loss up to the reference ceiling. -/
theorem lower_ranks (hd : Tendsto d atTop atTop) (h : Normalizer d c) (hz : z ≠ 0) :
    ∀ᶠ n in atTop, d n ≤ reference n →
      ∀ k ∈ Finset.Icc (firstRank n) (bulkRank n (d n)),
        uniformProbability (fun x : RowSliceMatrix n (d n) =>
          ¬Above (fullShiftedSliceMatrix (z * (c n : ℂ)) x) k (target n (d n) k)) ≤
            rankError n k := by
  filter_upwards [ready_small hd h hz] with n hr
  intro hs k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
  have p : Prefix n (d n) n n k := ⟨h₁,by unfold jump; omega,le_rfl,le_rfl,by omega⟩
  simpa only [Fail,sample_full] using (hr hs).ranks p (Function.Embedding.refl _)

end Dense

end CircularLaw
