import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Held items of a preparation

Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite items and entering prefixes paid by the same earlier request. -/
def HeldPreparationItems (L R : PacketRequest m n k b) : Prop :=
  HeldItemsCovered L R ∧ HeldEntryPrefixes L R

/-- The request announces the fixed zero labels and uses of the core.
Source: 03-separation.tex:91–112; 04-calculus.tex:141–158. -/
def ListsFixedZeros (C : PacketCore Tag F n b) (R : PacketRequest m n k b) : Prop :=
  fixedZeroLabels m ⊆ R.labels ∧ ∀ u ∈ fixedZeroUses C, u ∈ R.domainUses

/-- The derivative demands of a preparation read only the requested words. -/
def PreparationReadsWords (prepare : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ ⦃R Q : PacketRequest m n k b⦄, R.derivatives ⊆ Q.derivatives → (prepare R).derivatives ⊆ (prepare Q).derivatives

/-- The preparation of an earlier request which lists the fixed zero items
pays the items and entering prefixes of a later prepared request. The first
source plan lists these zeros and every later request retains them.
Source: 03-separation.tex:91–112,132–147,191–205;
04-calculus.tex:141–158,280–304. -/
def PreparationKeepsHeld (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ {L R}, ListsFixedZeros C L → HeldDemandsKept L R →
    HeldPreparationItems (prepare L) (prepare R)

/-- All cores on one flag use the same fixed zero items. -/
theorem withZeros_eq_of_core (C D : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    withZeros C R = withZeros D R := by
  have band : C.firstBand = D.firstBand :=
    Fin.ext (C.firstBand_zero.trans D.firstBand_zero.symm)
  simp only [withZeros, fixedZeroUses, fixedZeroTerminalBackgroundUses, band]

namespace HeldPreparationItems

/-- A refining earlier request with the same held joins pays all the same items. -/
theorem monoEarlier {L O R : PacketRequest m n k b}
    (paid : HeldPreparationItems L R) (refines : L.Refines O)
    (joins : O.retainedJoins ⊆ L.retainedJoins) : HeldPreparationItems O R := by
  obtain ⟨items, entries⟩ := paid
  have labels := refines.1
  have uses := refines.2.2.2.1
  have transitions := refines.2.2.2.2.2.2.1
  have norms := refines.2.2.2.2.2.2.2.1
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

end HeldPreparationItems

namespace ListsFixedZeros

variable {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}

/-- Refinement retains the fixed zero items. -/
theorem mono (zeros : ListsFixedZeros C R) (refines : R.Refines Q) : ListsFixedZeros C Q :=
  ⟨zeros.1.trans refines.1, fun u fixed => refines.2.2.2.1 u (zeros.2 u fixed)⟩

/-- All cores on one flag have the same fixed zero items. -/
theorem of_core (zeros : ListsFixedZeros C R) (D : PacketCore Tag F n b) : ListsFixedZeros D R := by
  have band : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  refine ⟨zeros.1, fun u fixed => zeros.2 u ?_⟩
  simpa only [fixedZeroUses, fixedZeroTerminalBackgroundUses, band] using fixed

/-- Padding a request which lists the fixed zeros adds no item. -/
theorem unpad (zeros : ListsFixedZeros C R) (paid : HeldPreparationItems (withZeros C R) Q) :
    HeldPreparationItems R Q :=
  paid.monoEarlier (withZeros_refines_of_paid C R zeros.1 zeros.2) Finset.Subset.rfl

end ListsFixedZeros

/-- The padded request lists the fixed zero items. -/
theorem listsFixedZeros_withZeros (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    ListsFixedZeros C (withZeros C R) := by
  classical
  exact ⟨Finset.subset_union_right, fun _ fixed => List.mem_append_right _ fixed⟩

namespace PreparationKeepsHeld

variable {C : PacketCore Tag F n b}

/-- The identity preparation adds no demands. -/
theorem identity (C : PacketCore Tag F n b) : PreparationKeepsHeld C id :=
  fun _ kept => ⟨kept.items, kept.entries⟩

/-- A preparation may read the fixed zero items in its earlier answer. -/
theorem of_withZeros {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (paid : ∀ {L R}, HeldDemandsKept L R →
      HeldPreparationItems (withZeros C (prepare L)) (prepare R)) :
    PreparationKeepsHeld C prepare :=
  fun zeros kept => (zeros.mono (refines _)).unpad (paid kept)

/-- The whole guard of a prepared pair. -/
theorem demands {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (law : PreparationKeepsHeld C prepare) (words : PreparationReadsWords prepare)
    (joins : ∀ R : PacketRequest m n k b, (prepare R).retainedJoins = R.retainedJoins)
    {L R : PacketRequest m n k b} (zeros : ListsFixedZeros C L) (kept : HeldDemandsKept L R) :
    HeldDemandsKept (prepare L) (prepare R) :=
  ⟨fun nonempty => words (kept.words (joins L ▸ nonempty)), (law zeros kept).1, (law zeros kept).2⟩

/-- Two finite preparations compose at the literal intermediate request. -/
theorem comp {M N : PacketRequest m n k b → PacketRequest m n k b}
    (outer : PreparationKeepsHeld C M) (inner : PreparationKeepsHeld C N)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (N R)) (words : PreparationReadsWords N)
    (joins : ∀ R : PacketRequest m n k b, (N R).retainedJoins = R.retainedJoins) :
    PreparationKeepsHeld C (fun R => M (N R)) :=
  fun zeros kept => outer (zeros.mono (refines _)) (inner.demands words joins zeros kept)

/-- The law depends on the flag alone. -/
theorem of_core {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (law : PreparationKeepsHeld C prepare) (D : PacketCore Tag F n b) :
    PreparationKeepsHeld D prepare :=
  fun zeros kept => law (zeros.of_core C) kept

end PreparationKeepsHeld

#print axioms PreparationKeepsHeld.of_withZeros
#print axioms PreparationKeepsHeld.comp
#print axioms PreparationKeepsHeld.of_core

end Hilbert16.Blueprint
