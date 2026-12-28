import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The rebase with nested rooms in the data of the derivatives

A datum has the rebase with nested rooms when every certified family rebased to a later request has, for every large
common shift, a certified successor whose angular rooms lie in those of the family (`RebaseWithRoomInclusions` with rooms
tracked). The data of a derivative keep it: their certified families are images of certified families of the packet's
datum along the base histories, the rebased family is the image of the packet's rebased family, and an image has the
rooms of its source (the evaluation map weakens the tests at the same backstep). So the data of the packets of all words
keep it when the datum of the packet has it.
Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The rebase with nested rooms of a datum, at its own rate, growth bound and certificate. -/
def RebaseRoomsOf {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True

/-- The clause of the frame texts is the clause of the derivative transport. -/
theorem rebaseWithRoomInclusions_iff {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (V : PacketAvailability C plan) (rate : ℝ)
    (growth : PacketRequest m n k b → ℝ) (certified : ∀ R, SelectedHistoryFamily V rate R → Prop) (track : Prop) :
    FramePolynomial.RebaseWithRoomInclusions V rate growth certified track ↔
      RebaseRoomsClause V rate growth certified track :=
  Iff.rfl

section Derivative

variable {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}

/-- The data of a derivative keep the rebase with nested rooms of the packet's datum.
Source: `03-separation.tex:78–112,1211–1299`; `04-calculus.tex:34–90,245–313`. -/
theorem rebaseRoomsOf_derivativeDataOf (D : PacketData C) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (reads : PreparationReadsWords K.evaluationMap.prepare) (h : RebaseRoomsOf D) :
    RebaseRoomsOf (derivativeDataOf C D S slot K hcover cutoffs reads) :=
  deriv_rebaseRooms D K reads h

end Derivative

variable (hm : 0 < m)

/-- The data of one step keep the rebase with nested rooms. -/
theorem rebaseRoomsOf_retainedKeptData (C : PacketCore Tag F n b) (D : PacketData C)
    (slot : ComplexDerivativeSlot (n + k)) (h : RebaseRoomsOf D) : RebaseRoomsOf (retainedKeptData hm C D slot) :=
  rebaseRoomsOf_derivativeDataOf D (retainedKept hm C D slot) _ _ (retainedKept_readsWords hm C D slot) h

/-- The data of the packets of all words keep the rebase with nested rooms when the datum of the packet has it.
Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/
theorem rebaseRoomsOf_retainedWordPacket (C : PacketCore Tag F n b) (D : PacketData C) (h : RebaseRoomsOf D)
    (word : List (ComplexDerivativeSlot (n + k))) : RebaseRoomsOf (retainedWordPacket hm C D word).2 := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
    change RebaseRoomsOf
      (retainedKeptData hm (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2 slot)
    exact rebaseRoomsOf_retainedKeptData hm _ _ slot ih

#print axioms rebaseWithRoomInclusions_iff
#print axioms rebaseRoomsOf_derivativeDataOf
#print axioms rebaseRoomsOf_retainedWordPacket

end Hilbert16.CleanRoom.JointGrowth
