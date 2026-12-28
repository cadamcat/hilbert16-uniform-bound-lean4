import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Answers on forward targets

The answers of a complex continuation on forward targets (`ForwardAnswers`) are, word for word, a continuation which
answers on forward targets in the sense of the replies with the angular positive estimates (`ForwardContinuation`).
The complex continuation of a frame datum at the marks has them (`OwnAnswers.ContinuesAtMarks`).
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:40–77,101–122,228–231,288–310`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A continuation which answers on forward targets answers on them. -/
theorem _root_.Hilbert16.CleanRoom.ForwardContinuation.answers {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} (forward : ForwardContinuation D continuation) :
    ForwardAnswers D continuation :=
  forward

/-- A continuation which answers on forward targets is one which answers on them in the sense of the replies. -/
theorem ForwardAnswers.continuation {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    (forward : ForwardAnswers D continuation) : ForwardContinuation D continuation :=
  forward

/-- The complex continuation of a datum at the marks answers on forward targets in the sense of the replies. -/
theorem OwnAnswers.ContinuesAtMarks.forwardContinuation {V : ServedChart C} {D : PacketData C}
    (continues : OwnAnswers.ContinuesAtMarks V D) :
    ∃ paths : RoomComplexPathSupply C D, MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧
      (ZeroGermsAgree C → PreparedReplyInputsBelow D paths) ∧ ForwardContinuation D paths := by
  obtain ⟨-, paths, marked, prepared, forward⟩ := continues
  exact ⟨paths, marked, prepared, forward.continuation⟩

/-- The complex continuation of a datum at the marks answers on forward targets. -/
theorem OwnAnswers.ContinuesAtMarks.forwardAnswers {V : ServedChart C} {D : PacketData C}
    (continues : OwnAnswers.ContinuesAtMarks V D) :
    ∃ paths : RoomComplexPathSupply C D, MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧
      ForwardAnswers D paths := by
  obtain ⟨-, paths, marked, -, forward⟩ := continues
  exact ⟨paths, marked, forward⟩

#print axioms Hilbert16.CleanRoom.ForwardContinuation.answers
#print axioms OwnAnswers.ContinuesAtMarks.forwardAnswers
#print axioms ForwardAnswers.continuation
#print axioms OwnAnswers.ContinuesAtMarks.forwardContinuation

end Hilbert16.CleanRoom.JointGrowth
