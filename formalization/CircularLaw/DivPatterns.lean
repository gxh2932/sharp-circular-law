import CircularLaw.DivWitnessTilt

/-!
# Counting affine sign patterns on a prescribed finite sample
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- Ties always receive the same answer. No generic-position assumption. -/
def testSet (S : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) (x : E) : Finset ι :=
  S.filter fun i => c i < L i x

def patterns (S : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) : Finset (Finset ι) :=
  S.powerset.filter fun T => ∃ x, testSet S L c x = T

omit [DecidableEq ι] in
theorem test_mem_patterns (S : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) (x : E) :
    testSet S L c x ∈ patterns S L c :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, rfl⟩

theorem shattered_subset {S T : Finset ι} {L : ι → E →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (h : (patterns S L c).Shatters T) : T ⊆ S := by
  obtain ⟨U, hU, hsub⟩ := h.exists_superset
  exact hsub.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)

theorem signs_on_shattered {S T : Finset ι} {L : ι → E →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (h : (patterns S L c).Shatters T) (p : T → Prop) :
    ∃ x : E, ∀ i : T, c i < L i x ↔ p i := by
  let U := (Finset.univ.filter p).image Subtype.val
  obtain ⟨A, hA, heq⟩ := h (t := U) (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property)
  obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hA).2
  refine ⟨x, fun i => ?_⟩
  have hi : i.val ∈ S := shattered_subset h i.property
  have hmem : i.val ∈ T ∩ testSet S L c x ↔ i.val ∈ U := by rw [heq]
  simpa [testSet, U, hi, Subtype.val_inj] using hmem

theorem shattered_independent {S T : Finset ι} {L : ι → E →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (h : (patterns S L c).Shatters T) :
    LinearIndependent ℝ (fun i : T => L i) := by
  by_contra hdep
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨x, hx⟩ := signs_on_shattered h (fun i => 0 < g i)
  obtain ⟨y, hy⟩ := signs_on_shattered h (fun i => g i < 0)
  have hpos (i : T) (hi : g i ≠ 0) : 0 < g i * L i (x - y) := by
    rw [map_sub]
    rcases lt_or_gt_of_ne hi with hneg | hp
    · exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr
        (lt_of_le_of_lt (le_of_not_gt (fun a => hneg.not_ge ((hx i).mp a).le)) ((hy i).mpr hneg)))
    · exact mul_pos hp (sub_pos.mpr
        (lt_of_le_of_lt (le_of_not_gt (fun a => hp.not_ge ((hy i).mp a).le)) ((hx i).mpr hp)))
  have hsum : 0 < ∑ i : T, g i * L i (x - y) := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, hpos j hj⟩
    by_cases hi : g i = 0
    · simp [hi]
    exact (hpos i hi).le
  have habs := congrArg (fun f : E →ₗ[ℝ] ℝ => f (x - y)) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at habs
  exact hsum.ne' habs

theorem shattered_card [Module.Finite ℝ E] {S T : Finset ι}
    {L : ι → E →ₗ[ℝ] ℝ} {c : ι → ℝ} (h : (patterns S L c).Shatters T) :
    T.card ≤ Module.finrank ℝ E := by
  have hi := (shattered_independent h).fintype_card_le_finrank
  rw [Module.finrank_linearMap ℝ ℝ E ℝ] at hi
  simpa using hi

end Divergent

end CircularLaw
