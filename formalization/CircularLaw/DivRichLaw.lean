import CircularLaw.DivReferenceRows

/-!
# Certification of sufficient conditional mass by an independent reference sample
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {n N s d k : ℕ} {z : ℂ}

theorem exists_block (h : Stage n N s d k z) (hB : BlockReady N d k) (f : Fin s ↪ Fin N) :
    ∃ D : Finset (Fin N), Disjoint D (seen f) ∧ D.card = blockSize k d := by
  have he : blockSize k d ≤ (outside (seen f)).card := by
    rw [outside_card,seen_card]
    have := hB.width_le
    have := h.hidden
    have := h.reserve_lower
    omega
  obtain ⟨D,hsub,hc⟩ := Finset.exists_subset_card_eq he
  exact ⟨D,Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hsub hi)).2,hc⟩

namespace Stage

theorem rich_law (h : Stage n N s d k z) (hB : BlockReady N d k)
    (f : Fin s ↪ Fin N) (D : Finset (Fin N)) (hD : Disjoint D (seen f))
    (hcard : D.card = blockSize k d)
    (hRef : Fail (referenceLabels f hD) d (jump*k) z (target n d (jump*k)) ≤ tiny) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      stepWide (sample f z x)ᴴ {0} n N k ∧ sv (sample f z x)ᴴ (s - reserve k) < gate n k ∧
        ¬rich (sample f z x) n k (drawSet (touch D) x)) ≤ tiny + 4*tiny := by
  let g := referenceLabels f hD
  have hd : d ≤ (outside D).card := by
    rw [outside_card,hcard]
    have := hB.width_le
    have := hB.fits
    have := hB.sparse
    omega
  letI := rowSlice_nonempty hd
  letI := rowSlice_nonempty (show d ≤ N by have := h.degree_visible; omega)
  let F := fun I (y : Fin s → RowSlice (outside D).card d) =>
    ¬Above (sample g z y) (jump*k) (target n d (jump*k)) ∨
      ¬Captures (referencePlane (sample g z y) (jump*k)) (boxLevel n N k) N k I
  apply le_trans (compare_reference (touch D) (avoidEquiv D d) _ F ?_)
  · refine (uniform_average_bound _ (fun y => ¬Above (sample g z y) (jump*k) (target n d (jump*k)))
      (show 0 ≤ 4*tiny by have := tiny_pos; positivity) ?_).trans (add_le_add_left hRef _)
    intro y hy
    have hh := (hB.draw D hcard).capture h.rows _ (reference_dim (sample g z y) (jump*k))
      (boxLevel n N k)
    exact (uniformProbability_mono (fun _ hx => hx.resolve_left hy)).trans hh
  · rintro x y hm ⟨hW,hsv,hr⟩
    by_cases hb : Above (sample g z y) (jump*k) (target n d (jump*k))
    · exact .inr (fun hc => hr (h.rich_of_reference _ _
        _ (change_support f hD z x y hm) (energy_switch _ _ x y z) hW hsv hb hc))
    exact .inl hb

theorem mass_law (h : Stage n N s d k z) (hB : BlockReady N d k)
    (f : Fin s ↪ Fin N) (D : Finset (Fin N)) (hD : Disjoint D (seen f))
    (hcard : D.card = blockSize k d)
    (hRef : Fail (referenceLabels f hD) d (jump*k) z (target n d (jump*k)) ≤ tiny) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      mass f z x n k < massGoal ∧ sv (sample f z x)ᴴ (s - reserve k) < gate n k) ≤ 7*tiny := by
  have he := rare_rich (n := n) (by have := h.degree_visible; omega : d ≤ N)
    hB.rank f z D hD (by rw [hcard]; exact hB.cost)
  have hr := h.rich_law hB f D hD hcard hRef
  refine le_trans (prob_split (h.spread_left f) (q := tiny + (tiny + 4*tiny)) ?_) (by linarith)
  refine prob_split he ((uniformProbability_mono ?_).trans hr)
  rintro x ⟨hx,hw,hl,hv⟩
  exact ⟨not_not.mp hw,hv,fun ha => hx ⟨hl,ha⟩⟩

end Stage

end Divergent

end CircularLaw
