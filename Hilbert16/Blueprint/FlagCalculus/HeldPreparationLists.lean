import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Held items read from finite lists

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false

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

theorem PacketRequest.SameGrowthShape.listsItems {L O : PacketRequest m n k b}
    (h : L.SameGrowthShape O) : ListsItems L O :=
  ⟨h.1.subset, fun _ mem => h.2.1 ▸ mem, fun _ mem => h.2.2.1 ▸ mem⟩

theorem ListsItems.trans {L O Q : PacketRequest m n k b} (first : ListsItems L O)
    (second : ListsItems O Q) : ListsItems L Q :=
  ⟨first.labels.trans second.labels, fun u mem => second.uses u (first.uses u mem),
    fun t mem => second.transitions t (first.transitions t mem)⟩

/-- The fixed zero items stay in every request which lists the earlier items. -/
theorem ListsFixedZeros.of_lists {C : PacketCore Tag F n b} {L O : PacketRequest m n k b}
    (zeros : ListsFixedZeros C L) (lists : ListsItems L O) : ListsFixedZeros C O :=
  ⟨zeros.1.trans lists.labels, fun u fixed => lists.uses u (zeros.2 u fixed)⟩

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

/-- An earlier request which lists the fixed zeros pays what was paid by a padded one. -/
theorem unpadLists {C : PacketCore Tag F n b} {L O R : PacketRequest m n k b}
    (paid : HeldPreparationItems (withZeros C L) R) (lists : ListsItems L O)
    (zeros : ListsFixedZeros C O) (norms : L.normalizations ⊆ O.normalizations)
    (joins : O.retainedJoins ⊆ L.retainedJoins) : HeldPreparationItems O R := by
  classical
  exact paid.monoLists
    ⟨Finset.union_subset lists.labels zeros.1,
      fun u mem => (List.mem_append.mp mem).elim (lists.uses u) (zeros.2 u), lists.transitions⟩
    norms joins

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

/-- The zero prefix at each band is one of the fixed zero labels. -/
theorem zeroPrefix_mem_fixedZeroLabels (sign : Bool) (a : Fin m) :
    (sign, (⟨a.castSucc, 0⟩ : PacketLabel m)) ∈ fixedZeroLabels m := by
  classical
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨⟨sign, ⟨a.castSucc, 0⟩, none, a, .band⟩, ?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨sign, by cases sign <;> simp,
    List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩

/-- The selected packet plan pays the held items and entering prefixes of each
later plan by its earlier answer, once the earlier request lists the fixed zeros.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,291–313. -/
def PlanKeepsHeld {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  PreparationKeepsHeld C (fun R => (D.plan R).working)

/-- Announcing the same labels and uses in both requests keeps the held demands.
Source: 03-separation.tex:132–147,191–205. -/
theorem HeldDemandsKept.addFixed {L R L' R' : PacketRequest m n k b} (kept : HeldDemandsKept L R)
    (S : Bool × PacketLabel m → Prop) (U : PacketDomainUse m → Prop)
    (earlierLabels : ∀ x, x ∈ L'.labels ↔ x ∈ L.labels ∨ S x)
    (laterLabels : ∀ x, x ∈ R'.labels → x ∈ R.labels ∨ S x)
    (earlierUses : ∀ u, u ∈ L'.domainUses ↔ u ∈ L.domainUses ∨ U u)
    (laterUses : ∀ u, u ∈ R'.domainUses → u ∈ R.domainUses ∨ U u)
    (earlierTransitions : L'.transitions = L.transitions)
    (laterTransitions : R'.transitions = R.transitions)
    (norms : L'.normalizations = L.normalizations) (norms' : R'.normalizations = R.normalizations)
    (joins : L'.retainedJoins = L.retainedJoins)
    (words : L'.derivatives = L.derivatives) (words' : R'.derivatives = R.derivatives) :
    HeldDemandsKept L' R' := by
  have old {x : Bool × PacketLabel m} (listed : x ∈ L.labels) : x ∈ L'.labels :=
    (earlierLabels x).mpr (Or.inl listed)
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro held
    rw [words, words']
    exact kept.words (joins ▸ held)
  · intro j joined x listed near
    exact (earlierLabels x).mpr ((laterLabels x listed).imp
      (fun asked => kept.items.labels j (joins ▸ joined) x asked near) id)
  · intro j joined u listed near
    exact (earlierUses u).mpr ((laterUses u listed).imp
      (fun asked => kept.items.uses j (joins ▸ joined) u asked near) id)
  · intro j joined r listed
    rw [norms]
    exact kept.items.normalizations j (joins ▸ joined) r (norms' ▸ listed)
  · intro j joined t listed near fresh
    rw [laterTransitions] at listed
    rw [earlierTransitions] at fresh
    exact old (kept.items.transitions j (joins ▸ joined) t listed near fresh)
  · intro j joined t listed near
    rw [laterTransitions] at listed
    rw [earlierTransitions]
    exact kept.items.earlierTransitions j (joins ▸ joined) t listed near
  · intro j joined
    obtain ⟨labels, uses, transitions⟩ := kept.entries j (joins ▸ joined)
    refine ⟨?_, ?_, ?_⟩
    · intro x listed fresh deeper
      rcases laterLabels x listed with asked | fixed
      · exact old (labels x asked (fun prior => fresh (old prior)) deeper)
      · exact (fresh ((earlierLabels x).mpr (Or.inr fixed))).elim
    · intro u listed fresh owned later
      rcases laterUses u listed with asked | fixed
      · exact (uses u asked (fun prior => fresh ((earlierUses u).mpr (Or.inl prior))) owned later).imp id
          (fun prior => old prior)
      · exact (fresh ((earlierUses u).mpr (Or.inr fixed))).elim
    · intro t listed fresh deeper
      rw [laterTransitions] at listed
      rw [earlierTransitions] at fresh
      exact old (transitions t listed fresh deeper)

#print axioms HeldPreparationItems.monoLists
#print axioms HeldPreparationItems.union
#print axioms HeldDemandsKept.addFixed

end Hilbert16.Blueprint
