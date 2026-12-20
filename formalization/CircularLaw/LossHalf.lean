import CircularLaw.LossCost
import CircularLaw.LossSparse

/-!
# Uniform removal up to half density by a sparse reference
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

def fails {n d : ℕ} (z : ℂ) (r ε : ℝ) (x : RowSliceMatrix n d) : Prop :=
  bad (normalizedMatrix x - z • 1) r ε

set_option maxHeartbeats 800000 in
theorem half_removable {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hh : ∀ᶠ n in atTop, 2*d n ≤ n) {z : ℂ} (hz : z ≠ 0) :
    Removable (Ω := fun n => RowSliceMatrix n (d n))
      (fun _ x => normalizedMatrix x - z • 1) := by
  intro ε hε
  have he : 0 < ε/4 := by positivity
  have he' : 0 < ε/8 := by positivity
  obtain ⟨r,hr,hb⟩ := sparse_removable (anchor_diverges hd) (anchor_sparse d) hz _ he
  refine ⟨r,hr,?_⟩
  have h := ((half_tail hd hh hz he').add hb).add
    ((fixed_compare hd hh z hr he).add (reference_limit hd hz _ he'))
  simp only [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => uniformProbability_nonneg _)) ?_ h
  filter_upwards [hh,anchor_half hh] with n hn ha
  unfold tail
  change uniformProbability (fails z r ε : RowSliceMatrix n (d n) → Prop) ≤ _
  have h1 := first_marginal (d := d n) (by omega : anchor d n ≤ n)
  have h2 := second_marginal (a := anchor d n) (by omega : d n ≤ n)
  rw [← h1,← h1 (exception (ε/8) z),
    ← h2 (fun y => bad (degreeNormalizedMatrix y - z • 1) r (ε/4)),
    ← h2 (fun y => ε/8 < |normalizedLogDeterminant
      (scaled (Real.sqrt (anchor d n)) y) z - circularLogPotential z|)]
  refine le_trans (uniformProbability_mono ?_) ((uniformProbability_or_le _ _).trans
    (add_le_add (uniformProbability_or_le _ _) (uniformProbability_or_le _ _)))
  intro x hx
  by_contra hbad
  simp only [exception,not_or,not_lt] at hbad
  refine gap_compare hbad.1.2 hbad.1.1.1 hbad.2.1 ?_ hx
  rw [sub_div]
  have hv := abs_sub_le (normalizedLogDeterminant
    (normalizedMatrix (fun i => (x i).1)) z) (circularLogPotential z)
      (normalizedLogDeterminant (scaled (Real.sqrt (anchor d n)) (fun i => (x i).2)) z)
  rw [abs_sub_comm (circularLogPotential z)] at hv
  exact hv.trans ((add_le_add hbad.1.1.2 hbad.2.2).trans_eq (by ring))

end LogLoss

end CircularLaw
