import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledSharedHead
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The native data of a solved list from the first scalar

At the common cap the source of the first occurrence provides the
frame for all the joinless readings. At any smaller prescribed cap
the same construction provides a source for the derivative histories.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,795–817,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}
  {shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q}
  (inside : ∀ e, (Y e).core.realDomain ⊆ C.realDomain)
  {head : Fin v}

theorem nativeHead_from_first {ctx : PacketData C}
    (frame : ctx.carrier = V.carrier) (receipts : DatumReceipts ctx) (retained : RetainedContinuation ctx V.mark)
    (rate : ctx.uniform_forward_anchors.rateConstant = 2) (classes : ScheduledPlanClasses ctx)
    (inputs : ∃ U : RoomComplexPathSupply C ctx,
      MarkedSamples V.mark U.rooms U.evaluations U.ready ∧ ScheduledHalfInputs U)
    (source : D.LocalSources shape head (inside head)) (bounds : ScheduledSourceBounds m b)
    (register : ∀ area ⊆ bounds.area, D.SourcesAt shape head (inside head) ctx area bounds.ceiling bounds.positive) :
    ∃ H : NativeHead D.allActive shape inside, H.context = ctx :=
  ⟨⟨ctx, frame, receipts, retained, rate, classes, inputs, source.of_head inside,
    PreparedListAnswerData.joinless_of_head inside (PreparedListAnswerData.joinless_of_capped inside bounds register)⟩,
    rfl⟩

#print axioms nativeHead_from_first

end Hilbert16.CleanRoom.Route
