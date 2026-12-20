import CircularLaw.DivRankInduction

/-!
# Uniform estimates at all visible sizes and ranks
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {d : ℕ → ℕ}

theorem eventually_half (hd : Tendsto d atTop atTop) (hs : SparseDegrees d) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ 2*N → Regime N (d n) ∧ spreadEnvelope N (d n) ≤ tiny := by
  have ha : 0 < alpha/2 := half_pos alpha_pos
  unfold SparseDegrees at hs
  filter_upwards [eventually_regime hd hs,hs.eventually (gt_mem_nhds ha),
    (spreadEnvelope_limit hd).eventually (gt_mem_nhds (show 0 < tiny/8 by have := tiny_pos; positivity))]
    with n hr hc he
  intro N hN
  have hn := hr.1.population
  have hN0 : 0 < N := by omega
  have hh : (n:ℝ) ≤ 2*N := by exact_mod_cast hN
  refine ⟨⟨hN0,hr.1.large,?_,?_⟩,?_⟩
  · have hu := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hc
    linarith only [hu,mul_le_mul_of_nonneg_left hh alpha_pos.le]
  · linarith only [hr.2,mul_le_mul_of_nonneg_left hh beta_pos.le]
  · have hi : (N:ℝ)⁻¹ ≤ 2*(n:ℝ)⁻¹ := by
      field_simp
      linarith only [hh]
    have hj := pow_le_pow_left₀ (by positivity) hi 3
    unfold spreadEnvelope at he ⊢
    linarith only [he,hj, Real.exp_pos (-(d n:ℝ)/16),Real.exp_pos (-(d n:ℝ)/32)]

theorem eventually_room (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, c * bulkRank n (d n) ≤ (n:ℝ) := by
  filter_upwards [(bulkRank_limit hd hs).eventually (gt_mem_nhds (inv_pos.mpr hc)),
    eventually_gt_atTop 0] with n he hn
  have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp he
  exact ((lt_inv_mul_iff₀ hc).mp hh).le

theorem eventually_rank_limit :
    ∀ᶠ n : ℕ in atTop, rankError n (firstRank n) ≤ tiny := by
  filter_upwards [rankError_limit.eventually (gt_mem_nhds tiny_pos),eventually_gt_atTop 0] with n he hn
  exact (le_mul_of_one_le_left (by unfold rankError; positivity)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)).trans he.le

theorem eventually_scalar (hd : Tendsto d atTop atTop) :
    ∀ᶠ n in atTop, 2 * (sliceSmallBallDegreeConstant beta / Real.sqrt (d n : ℝ)) ≤ tiny := by
  have hc : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have ht : Tendsto (fun n => sliceSmallBallDegreeConstant beta / Real.sqrt (d n : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hc)
  have he := ht.const_mul 2
  rw [mul_zero] at he
  exact (he.eventually (gt_mem_nhds tiny_pos)).mono fun _ h => h.le

theorem eventually_first
    (hu : ∀ᶠ n in atTop, (d n:ℝ) ≤ Real.rpow (Real.log n) (3/2)) :
    ∀ᶠ n in atTop, 1024 * d n ≤ firstRank n := by
  have he : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^(3/2:ℝ) / (n:ℝ)^(3/4:ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (3/2) (s := 3/4) (by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1/1024 by norm_num)),
    hu,eventually_gt_atTop 0] with n he' hu' hn
  have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^(3/4:ℝ))).mp he'
  rw [Real.rpow_eq_pow] at hu'
  exact_mod_cast (show 1024*(d n:ℝ) ≤ firstRank n by
    linarith only [hh,hu',(firstRank_bounds hn).1])

end Divergent

end CircularLaw
