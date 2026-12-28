import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Room fit across prepared evaluation maps and packet restrictions

Clauses of a prepared (or loose) evaluation map and of a packet restriction, read by the overlay
transports of the forward family clauses. The room-fit clause of a preparation
(`PreparationRoomFit`, FlagCalculus/PreparationRoomFitClause.lean) is a field of both map records
(`prepare_roomFit`); the sidecars below read it.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,280–304. -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A preparation acts on the room of a request through a room map alone: preparing `R` on the room
`O` gives the preparation of `R` on the room `ρ O`. Every overlay preparation in the tree cuts or
refines the room by a rule that reads only the room (`coordinatePrepare`'s ball, the source plan's
bounded refinement) and makes its items from the items alone. An overlay transport reads it to
place a successor history on the old history's room.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,245–313. -/
def PreparationRoomSplit (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∃ ρ : OrdinaryRoom n b → OrdinaryRoom n b, ∀ (R : PacketRequest m n k b) (O : OrdinaryRoom n b),
    prep (R.withRoom O) = (prep R).withRoom (ρ O)

/-- A preparation retains a fitted room when the later input has the same ordinary room.
The fit premise pays the additional item domains before the later preparation is chosen.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def PreparationKeepsFittedRooms (Q : PacketCore Tag F n b)
    (prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ K L O : PacketRequest m n k b,
    K.Refines L → K.ordinary = L.ordinary →
    OrdinaryRoomFits Q (K.overlay O) L → (prep K).Refines O →
      O.ordinary.smaller ⊆ (prep L).ordinary.smaller ∧
      O.ordinary.larger ⊆ (prep L).ordinary.larger

/-- The source requests of an overlay add no demand that a base room does not fit: for every
request `O` refined by the preparation of `K`, the room of `O` fits the source request `src K` on
`Q` over the items of `K` (the uses, labels and transitions that `src` adds for its own tree).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,245–313. -/
def SourceRoomFit (Q : PacketCore Tag F n b)
    (src prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ K O : PacketRequest m n k b, (prep K).Refines O → OrdinaryRoomFits Q (K.overlay O) (src K)

/-- The room-fit sidecar of a prepared evaluation map. -/
def PreparedRoomFitTransport {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) : Prop :=
  PreparationRoomFit C Q M.prepare

/-- The room-fit sidecar of a loose evaluation map. -/
def LooseRoomFitTransport {C Q : PacketCore Tag F n b}
    (M : LooseEvaluationMap C Q) : Prop :=
  PreparationRoomFit C Q M.prepare

/-- Every prepared evaluation map has its room-fit sidecar: the field `prepare_roomFit`. -/
theorem PreparedPacketEvaluationMap.roomFitTransport {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) : PreparedRoomFitTransport M :=
  M.prepare_roomFit

/-- Every loose evaluation map has its room-fit sidecar: the field `prepare_roomFit`. -/
theorem LooseEvaluationMap.roomFitTransport {C Q : PacketCore Tag F n b}
    (M : LooseEvaluationMap C Q) : LooseRoomFitTransport M :=
  M.prepare_roomFit

/-- A packet restriction from `C` to `D` has, coordinate by coordinate, coefficient domains
inside those of `C` (the same-coordinate relation for restriction overlays).
Source: 04-calculus.tex:34–42,46–77. -/
def RestrictionCoefficientDomain {C D : PacketCore Tag F n b}
    (_r : PacketRestriction C D) : Prop :=
  ∀ (sign : Bool) (ν : Space m),
    (D.coefficient sign ν).domain ⊆ (C.coefficient sign ν).domain

end Hilbert16.Blueprint
