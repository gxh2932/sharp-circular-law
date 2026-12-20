import CircularLaw.DivStepSpread

/-!
# A scalar small-ball estimate on visible coordinates of an independent row
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {m N d : ℕ}

def extendZero (f : Fin m ↪ Fin N) (v : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (Function.extend f v.ofLp 0)

theorem extendZero_apply (f : Fin m ↪ Fin N) (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    extendZero f v (f i) = v i := f.injective.extend_apply _ _ _

theorem extendZero_spread (f : Fin m ↪ Fin N) (v : EuclideanSpace ℂ (Fin m))
    {a : ℝ} (ha : 0 < a) (hn : 0 < N)
    (h : ∀ w, wideSize N ≤ (deviations v w (a / Real.sqrt N)).card) :
    sourceNonAlmostConstant beta (a/2) (extendZero f v) := by
  intro w
  let T := Finset.univ.filter (fun j => ‖extendZero f v j - w‖ ≤ a / 2 / Real.sqrt N)
  let S := deviations v w (a / Real.sqrt N)
  have hlt : a / 2 / Real.sqrt N < a / Real.sqrt N :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hh : S.map f ⊆ Tᶜ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    refine Finset.mem_compl.mpr fun hm => ?_
    have hu := (Finset.mem_filter.mp hm).2
    rw [extendZero_apply] at hu
    exact hlt.not_ge ((Finset.mem_filter.mp hi).2.trans hu)
  have he := Finset.card_le_card hh
  rw [Finset.card_map, Finset.card_compl, Fintype.card_fin] at he
  have hT : T.card ≤ N := by simpa using Finset.card_le_univ T
  have ht : ((wideSize N : ℕ) : ℝ) + T.card ≤ N := by
    exact_mod_cast (show wideSize N + T.card ≤ N by have : wideSize N ≤ S.card := h w; omega)
  change (T.card : ℝ) ≤ _
  linarith only [ht,wideSize_lower N]

def fresh (f : Fin m ↪ Fin N) (u : EuclideanSpace ℂ (Fin m)) (x : RowSlice N d) :=
  rowAdjointVector (restrictVector f (rowSliceEuclideanRow x) + u)

theorem fresh_inner (f : Fin m ↪ Fin N) (u v : EuclideanSpace ℂ (Fin m)) (x : RowSlice N d) :
    ⟪fresh f u x,v⟫_ℂ = (∑ j ∈ x.val, extendZero f v j) + ∑ i, v i * u i := by
  have hh : (∑ i, v i * rowEntry x (f i)) = ∑ j ∈ x.val, extendZero f v j := by
    have he : (∑ i, v i * rowEntry x (f i)) =
        ∑ j, extendZero f v j * rowEntry x j := by
      apply Fintype.sum_of_injective f f.injective
      · intro j hj
        simp [extendZero, Function.extend_apply' _ _ j hj]
      · intro i
        rw [extendZero_apply]
    rw [he]
    simp [rowEntry, mul_ite]
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← hh, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fresh, Pi.star_apply, row_adjoint_vector_apply, star_star, PiLp.add_apply,
    restrictVector, rowSliceEuclideanRow, WithLp.ofLp_toLp, mul_add]

theorem fresh_scalar (f : Fin m ↪ Fin N) (u v : EuclideanSpace ℂ (Fin m))
    {a : ℝ} (ha : 0 < a) (hd : 0 < d) (hN : 2*d ≤ N)
    (h : ∀ w, wideSize N ≤ (deviations v w (a / Real.sqrt N)).card) :
    uniformProbability (fun x : RowSlice N d =>
      ‖⟪v,fresh f u x⟫_ℂ‖ ≤ a/2/Real.sqrt N) ≤ sliceSmallBallDegreeConstant beta / Real.sqrt d := by
  have he := row_slice_nonalmost_small_ball_degree_bound hd hN beta_pos
    (show 0 < a/2 by positivity) _ (extendZero_spread f v ha (by omega) h)
  refine le_trans (uniformProbability_mono ?_) ((uniformProbability_le_finiteDiskConcentration
    (fun x : RowSlice N d => ∑ j ∈ x.val, extendZero f v j) _ (-(∑ i, v i * u i))).trans he)
  intro x hx
  rw [norm_inner_symm, fresh_inner] at hx
  simpa only [sub_neg_eq_add] using hx

end Divergent

end CircularLaw
