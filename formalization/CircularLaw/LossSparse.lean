import CircularLaw.LossCompare
import CircularLaw.LossBernoulli

/-!
# Uniform removal of regularization for sparse slices
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

theorem bad_unscale {n : ℕ} {A : Square n} {c r ε : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : bad ((c : ℂ)⁻¹ • A) r ε) : bad A (c*r) ε := by
  by_cases hz : A.det = 0
  · exact Or.inl hz
  have hu : ((c : ℂ)⁻¹ • A).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0))) hz
  exact Or.inr (by simpa only [gap_scale A hc hz hr] using h.resolve_left hu)

theorem sparse_removable {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : SparseDegrees d) {z : ℂ} (hz : z ≠ 0) :
    Removable (Ω := fun n => RowSliceMatrix n (d n))
      (fun _ x => degreeNormalizedMatrix x - z • 1) := by
  intro ε hε
  have hh : ∀ᶠ n in atTop, 2*d n ≤ n := by
    unfold SparseDegrees at hs
    filter_upwards [eventually_gt_atTop 0, hs.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1/2))] with n hn h
    have h' := (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp h
    exact_mod_cast (show 2 * (d n : ℝ) ≤ n by linarith)
  obtain ⟨r,hr,hb⟩ := bernoulli_radius hd hs hz hε
  refine ⟨r,hr,?_⟩
  have he : 0 < ε/4 := by positivity
  have ha := paired_zeros hd hs hz
  have hu := regularized_compare hd hs (fun n => z * (Real.sqrt (d n : ℝ) : ℂ)) hr _ he
  have hv := raw_limit hd hs hz (slice_tail hd hh hz) _ he
  simp only [sub_zero] at hu hv
  have h := (ha.add hb).add (hu.add hv)
  simp only [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => uniformProbability_nonneg _)) ?_ h
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  let E := fun x : RowSliceMatrix n (d n) => bad (degreeNormalizedMatrix x - z • 1) r ε
  have hm := (independent_square_slice_event_real n (d n) E).trans (finiteUniformMeasure_real E)
  change uniformProbability E ≤ _
  rw [← hm]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  intro x hx
  by_contra hbad
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_lt] at hbad
  have hc : 0 < Real.sqrt (d n : ℝ) := by positivity
  change bad (scaled (Real.sqrt (d n : ℝ)) x.1 - z • 1) r ε at hx
  rw [normalized_shift x.1 hc z] at hx
  exact gap_compare hbad.1.2 (fun hz' => hbad.1.1 (Or.inl hz')) hbad.2.1 hbad.2.2
    (bad_unscale hc hr hx)

end LogLoss

end CircularLaw
