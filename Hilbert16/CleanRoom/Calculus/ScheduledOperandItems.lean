import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledFixedItems
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledMatchingClosure
import Hilbert16.CleanRoom.Calculus.ScheduledOperandControls
import Hilbert16.CleanRoom.Calculus.ScheduledOrdinaryBackground
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
/-! # The finite receipts used by an operand preparation

Separate the choice of matching children from the preparation of
the operand. The preparation reads the same finite words, keeps
normalizations, and generates transitions only at their original
bands. The remaining items are checked on each held band.
Source: `03-separation.tex:91–112,132–147,191–205`;
`04-calculus.tex:34–77,141–158,223–241,291–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {P Z : FrameAtom C}
  {Y : Fin v → FrameAtom C} {x : Fin v}

/-- At the prepared demand the entering parent and every domain
and label on already selected bands have been announced. -/
def OperandMap.PreparedItems (f : OperandMap P Z) : Prop :=
  PreparationKeepsHeld P.core f.map.prepare

/-- Only the preparation of the operand is involved in this room
comparison. Both input fits include the actual generated children. -/
def OperandMap.PreparedBackgrounds (f : OperandMap P Z) : Prop :=
  ∀ {R Q : PacketRequest m n k b} {room : OrdinaryRoom n b}, R.Refines Q →
    OrdinaryRoomFits Z.core (R.withRoom room) Q → BackgroundRoomFits Z.core (R.withRoom room) Q →
    BackgroundRoomFits P.core ((f.map.prepare R).withRoom room) (f.map.prepare Q)

theorem OperandMap.PreparedItems.held {f : OperandMap P Z} (paid : f.PreparedItems)
    (reads : PreparationReadsWords f.map.prepare)
    (O R Q : PacketRequest m n k b) (joins : R.retainedJoins = O.retainedJoins)
    (fixed : ListsFixedZeros Z.core R) (held : HeldDemandsKept (O.withItems R) Q) :
    HeldDemandsKept (O.withItems (f.map.prepare R)) (f.map.prepare Q) := by
  obtain ⟨items, entries⟩ := paid (fixed.of_core P.core) (held_at_items joins held)
  have same := (f.map.controlsLoose R).retainedJoins.trans joins
  have prior (j : Fin m) (hj : j ∈ O.retainedJoins) : j ∈ (f.map.prepare R).retainedJoins :=
    same.symm ▸ hj
  exact ⟨fun some => reads (held.words some), ⟨fun j hj => items.labels j (prior j hj),
      fun j hj => items.uses j (prior j hj), fun j hj => items.normalizations j (prior j hj),
      fun j hj => items.transitions j (prior j hj), fun j hj => items.earlierTransitions j (prior j hj)⟩,
    fun j hj => entries j (prior j hj)⟩

theorem OperandMap.heldMatching (f : OperandMap (Y x) Z)
    (listed : ListsChildDomains Z.core) (paid : f.PreparedItems) (reads : PreparationReadsWords f.map.prepare)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q') :
    ((f.matching listed).rule (V := V) G shape).KeepsHeld := by
  intro o O R Q closed _ held
  change HeldDemandsKept (O.withItems (f.need (G x) R)) (f.need (G x) (closeChildren Z.core Q))
  rw [f.need_eq, f.need_eq]
  have prior : ClosedItems Z.core (O.withItems R) := ⟨closed.1.main, closed.1.background⟩
  have h := paid.held reads O R (closeChildren Z.core Q) closed.2.1 closed.2.2 (heldDemandsKept_closeChildren prior held)
  exact ⟨h.words, ⟨h.items.labels, h.items.uses, h.items.normalizations, h.items.transitions, h.items.earlierTransitions⟩,
      fun j hj => h.entries j hj⟩

theorem OperandMap.backgroundMatching (f : OperandMap P Z)
    (listed : ListsChildDomains Z.core) (paid : f.PreparedBackgrounds) :
    (f.matching listed).BackgroundDomains := by
  intro R Q room closed later main bg
  exact paid later (ordinaryRoomFits_closeChildren listed closed main) (backgroundRoomFits_closeChildren closed bg)

#print axioms OperandMap.PreparedItems.held
#print axioms OperandMap.heldMatching
#print axioms OperandMap.backgroundMatching

end Hilbert16.CleanRoom.JointGrowth
