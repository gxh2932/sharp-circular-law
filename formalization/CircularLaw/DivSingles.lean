import CircularLaw.DivBoxExpansion
import CircularLaw.DivRightExpansion

/-!
# Single incidences inside occupied boxes
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

/-- Aggregate collisions through a map of incidences to boxes. -/
def singles {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : Finset β :=
  (A.image f).filter (fun y => (A.filter (fun x => f x = y)).card = 1)

theorem singles_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    2 * (A.image f).card ≤ A.card + (singles A f).card := by
  have hsum : ∑ y ∈ A.image f, (A.filter fun x => f x = y).card = A.card := by
    simpa only [Finset.mem_image_of_mem, Finset.filter_true_of_mem
      (fun x hx => Finset.mem_image_of_mem f hx)] using
      Finset.sum_card_fiberwise_eq_card_filter A (A.image f) f
  rw [← hsum, singles, Finset.card_filter, ← Finset.sum_add_distrib, mul_comm 2,
    ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have h : 0 < (A.filter fun z => f z = f x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  split <;> omega

theorem singles_iff {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (y : β) :
    y ∈ singles A f ↔ ∃ x ∈ A, f x = y ∧ ∀ w ∈ A, f w = y → w = x := by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hy).2
    have hmem : x ∈ A.filter fun w => f w = y := by rw [hx]; simp
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp hmem
    refine ⟨x, ha, he, fun w hw h => ?_⟩
    exact Finset.mem_singleton.mp (hx ▸ (Finset.mem_filter.mpr ⟨hw, h⟩ :
      w ∈ A.filter fun z => f z = y))
  · rintro ⟨x, hx, rfl, h⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hx, Finset.card_eq_one.mpr ⟨x, ?_⟩⟩
    ext w
    simp only [Finset.mem_singleton, Finset.mem_filter]
    exact ⟨fun hw => h _ hw.1 hw.2, by rintro rfl; exact ⟨hx, rfl⟩⟩

def incidences {m n d : ℕ} (rows : Fin m → RowSlice n d) (S : Finset (Fin m)) :
    Finset ((_ : Fin m) × Fin n) := S.sigma (fun i => (rows i).val)

theorem card_incidences {m n d : ℕ} (rows : Fin m → RowSlice n d) (S : Finset (Fin m)) :
    (incidences rows S).card = d * S.card := by
  simp [incidences, Finset.card_sigma, mul_comm]

def singleBoxes {m n d : ℕ} (rows : Fin m → RowSlice n d) (S : Finset (Fin m))
    (box : Fin n → Fin n) : Finset (Fin n) :=
  singles (incidences rows S) (fun p => box p.2)

theorem singleBoxes_bound {m n d : ℕ} (rows : Fin m → RowSlice n d) (S : Finset (Fin m))
    (box : Fin n → Fin n) :
    2 * ((rowSliceOutNeighbours S rows).image box).card ≤
      d * S.card + (singleBoxes rows S box).card := by
  have he : (incidences rows S).image (fun p => box p.2) =
      (rowSliceOutNeighbours S rows).image box := by
    ext j
    simp only [Finset.mem_image, mem_rowSliceOutNeighbours, incidences, Finset.mem_sigma]
    constructor
    · rintro ⟨⟨i, l⟩, ⟨hi, hl⟩, rfl⟩
      exact ⟨l, ⟨i, hi, hl⟩, rfl⟩
    · rintro ⟨l, ⟨i, hi, hl⟩, rfl⟩
      exact ⟨⟨i,l⟩, ⟨hi, hl⟩, rfl⟩
  rw [← he, ← card_incidences rows S]
  exact singles_bound _ _

end Divergent

end CircularLaw
