import CircularLaw.DivRichLaw

/-!
# One-step pair estimate, given only a coarser rank estimate
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {n N s d k : ℕ} {z : ℂ}

def Coarser (n s d k : ℕ) (z : ℂ) :=
  ∀ M ≤ n, ∀ g : Fin s ↪ Fin M, Fail g d (jump*k) z (target n d (jump*k)) ≤ tiny

theorem Stage.new_column (h : Stage n N s d k z) (hB : BlockReady N d k)
    (f : Fin s ↪ Fin N) (j : Fin N) (hj : j ∉ seen f) (hRef : Coarser n s d k z) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      cap d < floorRidge n d k + ‖newColumn j x‖ ∨
        probeFailure (sample f z x)ᴴ (reserve k) (gate n k) (newColumn j x)) ≤ 9*tiny := by
  obtain ⟨D,hD,hcard⟩ := exists_block h hB f
  have hM := h.mass_law hB f D hD hcard (hRef _ (by rw [outside_card]; have := h.population; omega) _)
  have hP := h.column_probe f j hj
  refine le_trans (prob_split (h.column_norm j) (q := 7*tiny + tiny) ?_) (by linarith)
  refine prob_split hM ((uniformProbability_mono ?_).trans hP)
  rintro x ⟨hx,hn,hx'⟩
  have hv := hx'.resolve_left hn
  exact ⟨le_of_not_gt (fun hm => hx ⟨hm,hv.1⟩),hv⟩

theorem cast_corner (f : Fin (s+1) ↪ Fin N) (x : Fin (s+1) → RowSlice N d) (z : ℂ) :
    ((sample f z x).submatrix Fin.castSucc id).submatrix id Fin.castSucc =
      sample (Fin.castSuccEmb.trans f) z (fun i : Fin s => x i.castSucc) := by
  ext i j
  simp [sample_apply]

theorem unseen_last (f : Fin (s+1) ↪ Fin N) : f (Fin.last s) ∉ seen (Fin.castSuccEmb.trans f) := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i (f.injective hi)

theorem Stage.pair_law (h : Stage n N s d k z) (hB : BlockReady N d k)
    (f : Fin (s+1) ↪ Fin N) (hRef : Coarser n s d k z)
    (hp : 2 * (sliceSmallBallDegreeConstant beta / Real.sqrt d) ≤ tiny) :
    uniformProbability (fun x : Fin (s+1) → RowSlice N d =>
      pairMiss (sample f z x) (reserve k) (gate n k) (floorRidge n d k) (cap d)) ≤ 1/4096 := by
  letI := rowSlice_nonempty (show d ≤ N by have := h.degree_visible; omega)
  refine (uniformProbability_or_le _ _).trans
    ((add_le_add (b := 9*tiny) ?_ (h.fresh_row f hp)).trans (by unfold tiny; norm_num))
  simp only [colMiss,last_column,cast_corner]
  have hx := h.new_column hB (Fin.castSuccEmb.trans f) (f (Fin.last s)) (unseen_last f) hRef
  have hu := prob_restrict Fin.castSuccEmb hx
  simpa only [Fin.coe_castSuccEmb] using hu

end Divergent

end CircularLaw
