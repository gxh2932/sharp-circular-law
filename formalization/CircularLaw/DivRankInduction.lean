import CircularLaw.DivCornerLaw

/-!
# Closing the induction on intermediate singular values
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {n d M N k : ℕ} {z : ℂ}

namespace Ready

theorem advance (h : Ready n d z) (p : Prefix n d M N k) (hk : k < bulkRank n d)
    (f : Fin M ↪ Fin N)
    (hp : ∀ g : Fin (start M k) ↪ Fin N, Fail g d (2*k) z (target n d (2*k)) ≤ tiny)
    (hc : ∀ s, start M k ≤ s → s + reserve k ≤ M → Coarser n s d k z) :
    Fail f d k z (target n d k) ≤ rankError n k := by
  have hr := h.rank p
  obtain ⟨hM,_,hdN⟩ := h.geometry p
  have hs := h.scales k p.lower hk
  have hd : d ≤ N := by omega
  letI := rowSlice_nonempty hd
  have hm : 0 < M := by omega
  have hmn := p.visible.trans p.outer
  have ho := corner_probability hd f (Nat.sub_le M (4*k)) z
    (fun B => ¬Above B (2*k) (target n d (2*k))) (p := tiny) (hp _)
  have hb := h.bad_law p hk f hc
  apply le_trans _ (rankError_mono hm hmn le_rfl)
  apply amplify hm (sample f z) (sample_local f z)
  refine le_trans (prob_split ho (q := 1/16) ?_) (by unfold tiny; norm_num)
  refine (uniformProbability_mono ?_).trans hb
  rintro x ⟨h₁,h₂⟩
  have ha : Above (corner (array (sample f z x)) (start M k)) (2*k) (threshold n d (2*k)) :=
    fun i hi => (threshold_le hs.pos _ _).trans ((not_not.mp h₁) i hi)
  by_contra hnot
  have hh := deterministic (array (sample f z x)) hM (by omega) hs.floor_pos
    (threshold_pos hs.pos n (2*k)) (gate_pos n k) hs.gate_cap (hs.floor_start hmn)
    hs.payment ha (le_of_not_gt hnot)
  rw [array_corner] at hh
  exact h₂ (by simpa only [target, if_pos hk] using hh)

theorem ranks (h : Ready n d z) (p : Prefix n d M N k) (f : Fin M ↪ Fin N) :
    Fail f d k z (target n d k) ≤ rankError n k := by
  generalize he : jump * bulkRank n d - k = r
  induction r using Nat.strong_induction_on generalizing k M N with
  | h r ih =>
    have hr := h.rank p
    obtain ⟨hM,_,hdN⟩ := h.geometry p
    by_cases hk : k < bulkRank n d
    · apply h.advance p hk f
      · intro g
        have hp := parent_prefix p hk
        have hu := hp.upper
        exact (ih _ (by omega) hp g rfl).trans (h.small_error hp)
      · intro s hl _ m hm g
        have hsm : s ≤ m := by simpa using Fintype.card_le_of_embedding g
        have hp := jump_prefix p hk hl hsm hm
        have hu := hp.upper
        have hlt : k < jump*k := by unfold jump; omega
        exact (ih _ (by omega) hp g rfl).trans (h.small_error hp)
    · exact base_law (by have := h.degree; omega) hdN p.outer h.base (le_of_not_gt hk)
        (by omega) (by omega) f z

end Ready

end Divergent

end CircularLaw
