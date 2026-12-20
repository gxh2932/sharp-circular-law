import CircularLaw.DivPairLaw

/-!
# Uniform hypotheses and admissible prefixes for the descending induction
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

structure Ready (n d : ℕ) (z : ℂ) : Prop where
  base : BaseReady d
  degree : 1000000000000 ≤ d
  lower : 1024 * d ≤ firstRank n
  room : 100 * (jump * bulkRank n d) ≤ n
  scales : ∀ k, firstRank n ≤ k → k < bulkRank n d → Scale n d k
  cutoff : rankError n (firstRank n) ≤ tiny
  cost : 2 * (sliceSmallBallDegreeConstant beta / Real.sqrt d) ≤ tiny
  shift : 1 ≤ ‖z‖
  shiftTop : 16 * ‖z‖ ≤ d
  regime : ∀ N, n ≤ 2*N → Regime N d
  envelope : ∀ N, n ≤ 2*N → spreadEnvelope N d ≤ tiny
  small : ∀ N, n ≤ 2*N → 100 * (bulkRank n d : ℝ) ≤ beta * N
  block : ∀ N, n ≤ 2*N → ∀ k, firstRank n ≤ k → k < bulkRank n d → BlockReady N d k

structure Prefix (n d M N k : ℕ) : Prop where
  lower : firstRank n ≤ k
  upper : k ≤ jump * bulkRank n d
  visible : M ≤ N
  outer : N ≤ n
  missing : n-M ≤ 8*k

variable {n d M N k s : ℕ} {z : ℂ}

namespace Ready

theorem rank (h : Ready n d z) (p : Prefix n d M N k) : 2000000 ≤ k := by
  have := h.degree
  have := h.lower
  have := p.lower
  omega

theorem geometry (h : Ready n d z) (p : Prefix n d M N k) :
    6*k ≤ M ∧ n ≤ 2*start M k ∧ 2*d ≤ N := by
  have := p.missing
  have := p.upper
  have := p.lower
  have := p.visible
  have := h.room
  have := h.lower
  unfold start
  omega

theorem parent_prefix (p : Prefix n d M N k) (hk : k < bulkRank n d) :
    Prefix n d (start M k) N (2*k) := by
  have := p.lower
  have := p.visible
  have := p.missing
  have := p.outer
  unfold start
  constructor <;> (try unfold jump) <;> omega

theorem stage (h : Ready n d z) (p : Prefix n d M N k) (hk : k < bulkRank n d)
    (hl : start M k ≤ s) (hu : s+reserve k ≤ M) :
    Stage n N s d k z := by
  have hh := (h.geometry p).2.1
  have hn : n ≤ 2*s := by omega
  have hm := p.visible
  have hN : n ≤ 2*N := by omega
  refine ⟨h.scales k p.lower hk,h.regime N hN,h.degree,h.lower.trans p.lower,?_,
    p.outer,hn,?_,by omega,h.shift,h.shiftTop,h.envelope N hN⟩
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk.le) (by norm_num : (0:ℝ) ≤ 100)).trans
      (h.small N hN)
  have := p.missing
  unfold start at hl
  omega

theorem jump_prefix (p : Prefix n d M N k) (hk : k < bulkRank n d)
    (hl : start M k ≤ s) {m : ℕ} (hsm : s ≤ m) (hm : m ≤ n) :
    Prefix n d s m (jump*k) := by
  have := p.lower
  have := p.missing
  unfold start at hl
  constructor <;> (try unfold jump) <;> omega

theorem small_error (h : Ready n d z) (p : Prefix n d M N k) :
    rankError n k ≤ tiny := by
  apply (rankError_mono _ le_rfl p.lower).trans h.cutoff
  have := h.rank p
  have := p.upper
  have := h.room
  omega

end Ready

end Divergent

end CircularLaw
