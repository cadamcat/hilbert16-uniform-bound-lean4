import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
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

/-- The room-fit sidecar of a loose evaluation map. -/
def LooseRoomFitTransport {C Q : PacketCore Tag F n b}
    (M : LooseEvaluationMap C Q) : Prop :=
  PreparationRoomFit C Q M.prepare

end Hilbert16.Blueprint
