import CircularLaw.DivInductionLimits

/-!
# The rank bounds for every divergent degree below a logarithmic power
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {d : ℕ → ℕ} {z : ℂ}

def Slow (d : ℕ → ℕ) := ∀ᶠ n in atTop, (d n:ℝ) ≤ Real.rpow (Real.log n) (3/2)

theorem eventually_ready_at (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    {w : ℕ → ℂ} (hw : ∀ᶠ n in atTop, 1 ≤ ‖w n‖ ∧ 16 * ‖w n‖ ≤ d n) :
    ∀ᶠ n in atTop, 1024 * d n ≤ firstRank n → Ready n (d n) (w n) := by
  have hc : Tendsto (fun n => (d n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hi := intensity_pos
  have hb := beta_pos
  filter_upwards [eventually_base hd, hd.eventually_ge_atTop 1000000000000,
    eventually_room hd hs (100*jump) (by unfold jump; norm_num), eventually_scale hd hs,
    eventually_rank_limit, eventually_scalar hd, hw,
    eventually_half hd hs, eventually_room hd hs (200/beta) (by positivity),
    eventually_room hd hs (32*intensity) (by positivity),
    hc.eventually_ge_atTop (10^18*intensity*(1+massGoal))]
    with n hB hd' hj hscale hcut hcost hsft hhalf hsmall hroom hlarge
  intro hf
  refine ⟨hB,hd',hf,?_,hscale,hcut,hcost,hsft.1,hsft.2,fun N hN => (hhalf N hN).1,
    fun N hN => (hhalf N hN).2,?_,?_⟩
  · rw [mul_assoc] at hj
    exact_mod_cast hj
  · intro N hN
    have hh : (n:ℝ) ≤ 2*N := by exact_mod_cast hN
    rw [div_mul_eq_mul_div,div_le_iff₀ hb] at hsmall
    linarith only [hsmall,mul_le_mul_of_nonneg_left hh hb.le]
  · intro N hN k hk hq
    refine ⟨by omega,by omega,hlarge,?_⟩
    have hh : (n:ℝ) ≤ 2*N := by exact_mod_cast hN
    have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hq.le) hi.le
    linarith only [he,hh,hroom]

theorem eventually_ready (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    (hu : Slow d) (hz : z ≠ 0) :
    ∀ᶠ n in atTop, Ready n (d n) (z * (Real.sqrt (d n:ℝ) : ℂ)) := by
  filter_upwards [eventually_ready_at hd hs (eventually_frame_shift hd hz), eventually_first hu]
    with n hr hf
  exact hr hf

theorem rank_law (hd : Tendsto d atTop atTop) (hs : SparseDegrees d)
    (hu : Slow d) (hz : z ≠ 0) : RankEstimates d z := by
  filter_upwards [eventually_ready hd hs hu hz] with n h
  intro k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
  have p : Prefix n (d n) n n k := ⟨h₁,by unfold jump; omega,le_rfl,le_rfl,by omega⟩
  have he := h.ranks p (Function.Embedding.refl _)
  simpa only [Fail,sample_full] using he

theorem slow_law (hd : Tendsto d atTop atTop) (hu : Slow d) : CircularConvergence d := by
  have hs := sparse_degrees_of_log_power_upper d (3/2) hu
  exact circular_of_ranks d hd hs (fun _ hz => rank_law hd hs hu hz)

end Divergent

end CircularLaw
