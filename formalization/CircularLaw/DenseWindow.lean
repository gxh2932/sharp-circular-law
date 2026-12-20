import CircularLaw.DenseLeft
import CircularLaw.DivMinimumLaw

/-!
# Parameters for direct spreading from a single coordinate
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

structure Band (N d t : ℕ) (z : ℂ) (u δ : ℝ) : Prop where
  pop : 2 ≤ N
  pos : 0 < d
  half : 2*d ≤ N
  shift : 16*‖z‖ ≤ d
  room : 1 + t ≤ N
  comp : CompressionBudget N d 1 t 512
  switch : 0 < u
  final : 0 < δ
  shrink : δ ≤ u
  mass : ((N : ℝ) + ‖z‖) * δ ≤ u

variable {N d t : ℕ} {z : ℂ} {u δ : ℝ}

theorem Band.conj (h : Band N d t z u δ) : Band N d t (star z) u δ :=
  { h with shift := by simpa using h.shift, mass := by simpa using h.mass }

theorem Band.energy (h : Band N d t z u δ) : (u/2)^2 ≤ (t : ℝ) * u^2 := by
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast h.comp.sizes
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg u)]

theorem Band.trial (h : Band N d t z u δ) : 2 * Real.exp (-((d : ℝ) * (1 : ℕ)) / 32) ≤
    spreadFailure N d 1 1 := by
  have := h.pos
  unfold spreadFailure
  exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))

def amplitude (N : ℕ) := 1 / (100 * (N : ℝ))
def width (N : ℕ) := amplitude N / (2 * (N : ℝ))

theorem band (hN : 2 ≤ N) (hb : 2 ≤ beta * N)
    (hd : alpha * N ≤ d) (hh : 2*d ≤ N) (hz : 16 * ‖z‖ ≤ d) :
    Band N d (wideSize N) z (amplitude N) (width N) := by
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hh' : 2 * (d : ℝ) ≤ N := by exact_mod_cast hh
  have ht := wideSize_upper (N := N) (by linarith)
  have hl := wideSize_lower N
  have hs : 1 ≤ wideSize N := by exact_mod_cast (show (1 : ℝ) ≤ wideSize N by linarith)
  have hd' := Regime.density_sep N
  have hu : 0 < amplitude N := by unfold amplitude; positivity
  have hw : 0 < width N := by unfold width; positivity
  refine ⟨hN, ?_, hh, hz, ?_, ?_, hu, hw, ?_, ?_⟩
  · exact_mod_cast (show 0 < (d : ℝ) by linarith)
  · exact_mod_cast (show (1 : ℝ) + wideSize N ≤ N by linarith)
  · refine ⟨by norm_num, hs, ?_, ?_⟩
    · rw [Nat.cast_one]
      linarith
    · rw [Nat.cast_one]
      change 7 * beta * N + 512 * (2 + 5*(wideSize N : ℝ)) ≤ _
      linarith
  · exact div_le_self hu.le (by linarith : (1 : ℝ) ≤ 2 * N)
  · calc
      _ ≤ (2 * N : ℝ) * width N := mul_le_mul_of_nonneg_right (by linarith) hw.le
      _ = _ := mul_div_cancel₀ _ (by positivity)

theorem amplitude_small (hN : 2 ≤ N) : (N : ℝ) * (45 * amplitude N)^2 < 1 := by
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  unfold amplitude
  field_simp
  linarith

theorem cutoff (hN : 2 ≤ N) (hl : 1 ≤ Real.log N) :
    terminalRadius N ≤ width N ^ 2 / 2 ∧
    terminalRadius N ^ 2 ≤ (amplitude N / 2) ^ 2 := by
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hl' : Real.log N ≤ Real.log N ^ 5 := le_self_pow₀ hl (by norm_num)
  have hs : terminalRadius N ≤ 1 / ((N : ℝ) ^ 21) := by
    rw [one_div, ← Real.exp_log (pow_pos hp 21), Real.log_pow, ← Real.exp_neg]
    unfold terminalRadius
    rw [Real.exp_le_exp]
    norm_num
    linarith
  have hpow : (2 : ℝ)^17 ≤ (N : ℝ)^17 := by gcongr
  constructor
  · refine hs.trans ?_
    unfold width amplitude
    field_simp
    linarith
  · refine pow_le_pow_left₀ (terminal_pos N).le (hs.trans ?_) 2
    have hpow' : (2 : ℝ)^20 ≤ (N : ℝ)^20 := by gcongr
    unfold amplitude
    field_simp
    linarith

end Dense

end CircularLaw
