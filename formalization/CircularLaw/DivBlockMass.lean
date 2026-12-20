import CircularLaw.DivBlockCount

/-!
# One future block suffices to certify residual mass
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {N d k n s : ℕ}

def rich (A : Matrix (Fin s) (Fin s) ℂ) (n k : ℕ) (I : Finset (Fin s)) :=
  k ≤ 512 * (focus A n k ∩ I).card

theorem rare_rich (hd : d ≤ N) (hk : 0 < k) (f : Fin s ↪ Fin N) (z : ℂ)
    (D : Finset (Fin N)) (hD : Disjoint D (seen f))
    (hcost : (D.card:ℝ) * massGoal ≤ (k:ℝ)/512 * tiny) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      mass f z x n k < massGoal ∧ rich (sample f z x) n k (drawSet (touch D) x)) ≤ tiny := by
  apply exposed_bound hd (seen f)
  intro x
  by_cases hm : mass f z x n k < massGoal
  · apply prob_moment (g := fun y : ∀ i, RowSliceExposureFiber (seen f) (x i) =>
      ((focus (sample f z x) n k ∩ drawSet (touch D) (fun i => (y i).val)).card : ℝ))
      (show 0 < (k:ℝ)/512 by positivity) (fun _ => Nat.cast_nonneg _)
    · intro y hy
      have he := hy.2
      rw [observed_sample f z (observed_fiber _ x y)] at he
      rw [div_le_iff₀ (by norm_num), mul_comm]
      exact_mod_cast (show k ≤ 512 * _ from he)
    exact (rare_block_cost _ _ hD x _).trans
      ((mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _)).trans hcost)
  apply prob_empty tiny_pos.le
  intro y hy
  exact hm ((observed_mass f z (observed_fiber _ x y)).symm.trans_lt hy.1)

def intensity : ℝ := 10^24 / beta

theorem intensity_pos : 0 < intensity := by
  have := beta_pos
  unfold intensity
  positivity

theorem intensity_exact : intensity * beta = 10^24 :=
  div_mul_cancel₀ _ beta_pos.ne'

theorem intensity_large : 1 ≤ intensity := by
  unfold intensity
  rw [le_div_iff₀ beta_pos]
  linarith [beta_le_one]

def testSize (k : ℕ) : ℝ := 10^22 * (k:ℝ)

def unionCap (k : ℕ) : ℝ := 10^12 * (intensity * (k:ℝ))

def blockSize (k d : ℕ) : ℕ := ⌈intensity * k / d⌉₊

structure BlockReady (N d k : ℕ) : Prop where
  rank : 0 < k
  sparse : d ≤ k
  degree : 10^18 * intensity * (1+massGoal) ≤ d
  room : 16 * intensity * k ≤ N

end Divergent

end CircularLaw
