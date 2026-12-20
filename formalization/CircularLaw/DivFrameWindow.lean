import CircularLaw.DivRegime

/-!
# Explicit relative radii in a valid exposure frame
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def switchRadius (N d k : ℕ) (a : ℝ) := a * growthFactor N d k / 64
def finalRadius (N d k : ℕ) (a : ℝ) := switchRadius N d k a / (2 * massCap d)
def energyBudget (N d k : ℕ) (a : ℝ) :=
  (k : ℝ) * (switchRadius N d k a) ^ 2 / (Real.log ((N : ℝ) / k)) ^ 2

theorem cap_pos {d : ℕ} (hd : 0 < d) : 0 < massCap d :=
  div_pos (by positivity) alpha_pos

namespace Frame
variable {N M d k : ℕ} {z : ℂ} {a : ℝ}

theorem radius_pos (h : Frame N M d k z) (ha : 0 < a) : 0 < switchRadius N d k a :=
  div_pos (mul_pos ha (growthFactor_pos h.population h.pos h.seed)) (by norm_num)

theorem energy_lt (h : Frame N M d k z) (ha : 0 < a) :
    energyBudget N d k a <
      sourceGraphExpansion N d k * (a * growthFactor N d k) ^ 2 / 8 := by
  have hg := growthFactor_pos h.population h.pos h.seed
  have hk := h.seed
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast h.pos
  have hl : 0 < Real.log ((N : ℝ) / k) := zero_lt_one.trans_le h.log_seed
  have hu : 0 < (k : ℝ) * (a * growthFactor N d k)^2 := by positivity
  have hh := mul_le_mul_of_nonneg_right hdR hu.le
  unfold energyBudget switchRadius sourceGraphExpansion
  field_simp
  nlinarith

theorem energy_le (h : Frame N M d k z) (a : ℝ) :
    energyBudget N d k a ≤ (wideSize N : ℝ) * (switchRadius N d k a) ^ 2 := by
  have hl : 1 ≤ Real.log ((N : ℝ)/k) ^ 2 := by nlinarith [h.log_seed]
  exact (div_le_self (by positivity) hl).trans
    (mul_le_mul_of_nonneg_right (h.range.trans (wideSize_lower N)) (sq_nonneg _))

theorem window (h : Frame N M d k z) (ha : 0 < a) :
    Window N M d k (graphSize N d) (wideSize N) z a (switchRadius N d k a)
      (finalRadius N d k a) (energyBudget N d k a) 512 (massCap d) := by
  have hd := h.pos
  have hdN := h.degree_le
  have hu := h.radius_pos ha
  have hD := cap_pos hd
  have hg := growthFactor_pos h.population hd h.seed
  refine ⟨h.bigN, h.rows, h.near, h.loss, h.pairLoss,
    (Real.exp_le_exp.mpr (by norm_num : (64 : ℝ) ≤ 256)).trans h.large,
    by omega, h.seed, graphSize_pos h.population hd, graphSize_cap hd h.sparse,
    graphSize_log h.population (by linarith [exp256_large, h.large]),
    h.budget, h.target, h.shift, h.shiftTop, ha, hu, by unfold finalRadius; positivity,
    h.cap, h.cost h.rows, ?_, ?_, h.energy_lt ha, h.energy_le a⟩
  · unfold finalRadius
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right
      (show massCap d + ‖z‖ ≤ 2 * massCap d by linarith [h.cap, h.shiftTop]) hu.le]
  · unfold switchRadius
    nlinarith

end Frame

end Divergent

end CircularLaw
