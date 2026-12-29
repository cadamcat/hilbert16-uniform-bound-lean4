import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
/-! # Answers on forward targets

The answers of a complex continuation on forward targets (`ForwardAnswers`) are, word for word, a continuation which
answers on forward targets in the sense of the replies with the angular positive estimates (`ForwardContinuation`).
The complex continuation of a frame datum at the marks has them (`OwnAnswers.ContinuesAtMarks`).
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:40–77,101–122,228–231,288–310`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A continuation which answers on forward targets is one which answers on them in the sense of the replies. -/
theorem ForwardAnswers.continuation {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    (forward : ForwardAnswers D continuation) : ForwardContinuation D continuation :=
  forward

end Hilbert16.CleanRoom.JointGrowth
