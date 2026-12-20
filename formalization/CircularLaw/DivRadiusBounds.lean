import CircularLaw.DivGrowthLog

/-!
# Common tolerances for coordinate separation and the norm of the image
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M N d k : ℕ} {z : ℂ}

theorem exp_logGap (hn : 0 < N) (hk : 0 < k) :
    Real.exp (logGap N k) = (N : ℝ) / k := Real.exp_log (by positivity)

theorem cap_exp (h : 1 ≤ logGap N k) (hd : 0 < d)
    (hlog : Real.log (d : ℝ) ≤ 16 * logGap N k) :
    2 * massCap d ≤ Real.exp (512 * logGap N k) := by
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp 16]
  have heq : 2 * massCap d = 16 * (d : ℝ) * Real.exp 256 := by
    unfold massCap alpha
    rw [Real.exp_neg]
    field_simp
    ring
  rw [heq]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 (Nat.cast_nonneg _))
    (Real.exp_pos _).le).trans
  rw [← Real.exp_log (by positivity : 0 < (d : ℝ)), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem relative_energy_exp (h : 1 ≤ logGap N k) (hd : 0 < d) (hN : 0 < N) (hk : 0 < k)
    (hlog : Real.log (d : ℝ) ≤ 16 * logGap N k) :
    (d : ℝ) * (N / (k : ℝ)) * logGap N k ^ 2 ≤ Real.exp (512 * logGap N k) ^ 2 := by
  have he : (d : ℝ) ≤ Real.exp (16 * logGap N k) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hlog
  have hg : logGap N k ≤ Real.exp (logGap N k) := by linarith [Real.add_one_le_exp (logGap N k)]
  rw [← exp_logGap hN hk]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    (pow_le_pow_left₀ (gap_pos h).le hg 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem radius_le_final (f : Frame N M d k z)
    (hlog : Real.log (d : ℝ) ≤ 16 * logGap N k) :
    radius N k / Real.sqrt N ≤ finalRadius N d k (seedLevel N k) := by
  have hD := cap_pos f.pos
  have hn := f.population
  have he := (mul_le_mul_of_nonneg_left (cap_exp f.log_seed f.pos hlog)
    (radius_pos N k).le).trans (radius_margin hn f.pos f.seed f.log_seed hlog)
  exact (div_le_div_iff₀ (by positivity) (by positivity : 0 < 2 * massCap d)).mpr he

theorem radius_energy (f : Frame N M d k z)
    (hlog : Real.log (d : ℝ) ≤ 16 * logGap N k) :
    (d : ℝ) * radius N k ^ 2 ≤ energyBudget N d k (seedLevel N k) := by
  have h : 1 ≤ logGap N k := f.log_seed
  have hn := f.population
  have hk := f.seed
  have hg := gap_pos h
  have h₁ := pow_le_pow_left₀ (mul_nonneg (radius_pos N k).le (Real.exp_pos _).le)
    (radius_margin hn f.pos hk h hlog) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h₁
  have he := (mul_le_mul_of_nonneg_left (relative_energy_exp h f.pos hn hk hlog)
    (sq_nonneg (radius N k))).trans h₁
  change (d : ℝ) * radius N k ^ 2 ≤
    (k : ℝ) * switchRadius N d k (seedLevel N k) ^ 2 / logGap N k ^ 2
  field_simp at he ⊢
  linarith

theorem Wide.weaken {ρ ι : Type*} [Fintype ρ] [Fintype ι] {A : Matrix ρ ι ℂ}
    {C : Set ℂ} {t : ℕ} {a δ b δ' b' : ℝ} (h : Wide A C k t a δ b)
    (hδ : δ' ≤ δ) (hb : b' ≤ b) : Wide A C k t a δ' b' := by
  intro v hv hr w hw
  apply (h v hv (hr.trans hb) w hw).trans
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ.trans (Finset.mem_filter.mp hj).2⟩

end Divergent

end CircularLaw
