import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
/-! # Held items read from finite lists

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304.
-/

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every label, use and transition of the first request is listed by the second. -/
structure ListsItems (L O : PacketRequest m n k b) : Prop where
  labels : L.labels ⊆ O.labels
  uses : ∀ u ∈ L.domainUses, u ∈ O.domainUses
  transitions : ∀ t ∈ L.transitions, t ∈ O.transitions

theorem PacketRequest.Refines.listsItems {L O : PacketRequest m n k b} (h : L.Refines O) :
    ListsItems L O :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

namespace HeldPreparationItems

/-- An earlier request which lists more items pays the same later request. -/
theorem monoLists {L O R : PacketRequest m n k b} (paid : HeldPreparationItems L R)
    (lists : ListsItems L O) (norms : L.normalizations ⊆ O.normalizations)
    (joins : O.retainedJoins ⊆ L.retainedJoins) : HeldPreparationItems O R := by
  obtain ⟨items, entries⟩ := paid
  obtain ⟨labels, uses, transitions⟩ := lists
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j joined x listed near
    exact labels (items.labels j (joins joined) x listed near)
  · intro j joined u listed near
    exact uses u (items.uses j (joins joined) u listed near)
  · intro j joined r listed
    exact (items.normalizations j (joins joined) r listed).imp (fun old => norms old) id
  · intro j joined t listed near fresh
    exact labels (items.transitions j (joins joined) t listed near
      (fun old => fresh (transitions t old)))
  · intro j joined t listed near
    exact transitions t (items.earlierTransitions j (joins joined) t listed near)
  · intro j joined
    obtain ⟨labelEntries, useEntries, transitionEntries⟩ := entries j (joins joined)
    refine ⟨?_, ?_, ?_⟩
    · intro x new fresh deeper
      exact labels (labelEntries x new (fun old => fresh (labels old)) deeper)
    · intro u new fresh owned later
      exact (useEntries u new (fun old => fresh (uses u old)) owned later).imp id
        (fun old => labels old)
    · intro t new fresh deeper
      exact labels (transitionEntries t new (fun old => fresh (transitions t old)) deeper)

/-- Two later requests paid by one earlier request are paid together. -/
theorem union {O R S Q : PacketRequest m n k b} (first : HeldPreparationItems O R)
    (second : HeldPreparationItems O S)
    (labels : ∀ x ∈ Q.labels, x ∈ R.labels ∨ x ∈ S.labels)
    (uses : ∀ u ∈ Q.domainUses, u ∈ R.domainUses ∨ u ∈ S.domainUses)
    (transitions : ∀ t ∈ Q.transitions, t ∈ R.transitions ∨ t ∈ S.transitions)
    (norms : Q.normalizations ⊆ S.normalizations) : HeldPreparationItems O Q := by
  refine ⟨⟨?_, ?_, fun j joined r listed => second.1.normalizations j joined r (norms listed), ?_, ?_⟩, ?_⟩
  · intro j joined x listed near
    exact (labels x listed).elim (fun old => first.1.labels j joined x old near)
      (fun new => second.1.labels j joined x new near)
  · intro j joined u listed near
    exact (uses u listed).elim (fun old => first.1.uses j joined u old near)
      (fun new => second.1.uses j joined u new near)
  · intro j joined t listed near fresh
    exact (transitions t listed).elim (fun old => first.1.transitions j joined t old near fresh)
      (fun new => second.1.transitions j joined t new near fresh)
  · intro j joined t listed near
    exact (transitions t listed).elim (fun old => first.1.earlierTransitions j joined t old near)
      (fun new => second.1.earlierTransitions j joined t new near)
  · intro j joined
    refine ⟨?_, ?_, ?_⟩
    · intro x listed fresh deeper
      exact (labels x listed).elim (fun old => (first.2 j joined).1 x old fresh deeper)
        (fun new => (second.2 j joined).1 x new fresh deeper)
    · intro u listed fresh owned later
      exact (uses u listed).elim (fun old => (first.2 j joined).2.1 u old fresh owned later)
        (fun new => (second.2 j joined).2.1 u new fresh owned later)
    · intro t listed fresh deeper
      exact (transitions t listed).elim (fun old => (first.2 j joined).2.2 t old fresh deeper)
        (fun new => (second.2 j joined).2.2 t new fresh deeper)

end HeldPreparationItems

end Hilbert16.Blueprint
