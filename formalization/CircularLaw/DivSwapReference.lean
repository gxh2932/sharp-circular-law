import CircularLaw.DivTransferMass

/-!
# An exact coupling that exchanges every row avoiding the future block
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s : ℕ} {α β : Type*}

def swapAtMiss (b : α → Prop) (e : {a // ¬b a} ≃ β) (p : α × β) : α × β :=
  if h : b p.1 then p else ((e.symm p.2).val,e ⟨p.1,h⟩)

theorem swapAtMiss_twice (b : α → Prop) (e : {a // ¬b a} ≃ β) (p : α × β) :
    swapAtMiss b e (swapAtMiss b e p) = p := by
  by_cases h : b p.1
  · simp [swapAtMiss,h]
  have he := (e.symm p.2).property
  simp [swapAtMiss,h,he]

theorem swapAtMiss_hit (b : α → Prop) (e : {a // ¬b a} ≃ β) (p : α × β) :
    b (swapAtMiss b e p).1 ↔ b p.1 := by
  by_cases h : b p.1
  · simp [swapAtMiss,h]
  simp [swapAtMiss,h,(e.symm p.2).property]

def exchange (b : α → Prop) (e : {a // ¬b a} ≃ β) (p : (Fin s → α) × (Fin s → β)) :=
  (fun i => (swapAtMiss b e (p.1 i,p.2 i)).1,fun i => (swapAtMiss b e (p.1 i,p.2 i)).2)

def exchangePerm (b : α → Prop) (e : {a // ¬b a} ≃ β) :
    Equiv.Perm ((Fin s → α) × (Fin s → β)) :=
  Function.Involutive.toPerm (exchange b e) (by
    intro p
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (swapAtMiss_twice b e (p.1 i,p.2 i))
    exact congrArg Prod.snd (swapAtMiss_twice b e (p.1 i,p.2 i)))

theorem exchange_draw (b : α → Prop) (e : {a // ¬b a} ≃ β) (p : (Fin s → α) × (Fin s → β)) :
    drawSet b (exchange b e p).1 = drawSet b p.1 := by
  ext i
  rw [mem_draw,mem_draw]
  exact swapAtMiss_hit b e (p.1 i,p.2 i)

theorem exchange_match (b : α → Prop) (e : {a // ¬b a} ≃ β) (p : (Fin s → α) × (Fin s → β))
    (i : Fin s) (hi : ¬b (p.1 i)) : (exchange b e p).2 i = e ⟨p.1 i,hi⟩ := by
  simp [exchange,swapAtMiss,hi]

variable [Fintype α] [Fintype β] [Nonempty β]

theorem compare_reference (b : α → Prop) (e : {a // ¬b a} ≃ β) (E : (Fin s → α) → Prop)
    (F : Finset (Fin s) → (Fin s → β) → Prop)
    (h : ∀ x y, (∀ i (hi : ¬b (x i)), y i = e ⟨x i,hi⟩) → E x → F (drawSet b x) y) :
    uniformProbability E ≤ finiteMean (fun y =>
      uniformProbability (fun x : Fin s → α => F (drawSet b x) y)) := by
  let G := fun p : (Fin s → α) × (Fin s → β) => F (drawSet b p.1) p.2
  have he : uniformProbability E =
      uniformProbability (fun p : (Fin s → α) × (Fin s → β) => E p.1) := by
    rw [uniformProbability_prod_fubini]
    exact (finiteMean_const (α := Fin s → β) (uniformProbability E)).symm
  rw [he,← uniformProbability_prod_fubini G,← uniformProbability_reindex (exchangePerm b e) G]
  apply uniformProbability_mono
  intro p hp
  change F (drawSet b (exchange b e p).1) (exchange b e p).2
  rw [exchange_draw]
  exact h _ _ (exchange_match b e p) hp

end Divergent

end CircularLaw
