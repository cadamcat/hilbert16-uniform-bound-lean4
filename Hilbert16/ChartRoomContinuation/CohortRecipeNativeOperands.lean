import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ChartRoomContinuation.CohortRecipeRegisteredGerm
import Hilbert16.ChartRoomContinuation.PayloadRawCopies
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Operand germ receipts from concrete cohort members -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
  Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.TerminalAtlas

private theorem sampleGermCopies_of_rawRepresentativeCopies
    {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} (copies : RawRepresentativeCopies g)
    (old new : Tag) (x : ComplexSpace d) : SampleGermCopies g old new x := by
  intro r
  obtain ⟨q, tag, domain, value⟩ := copies new r.representative
  exact ⟨⟨q, domain.symm ▸ r.contains, tag⟩, EventuallyEq.of_eq value.symm⟩

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- At the selected independent input, a concrete original member or the
cohort context supplies a representative of its actual raw formula.
Source: `04-calculus.tex:95–109,223–241,689–711,795–817`. -/
theorem cohortNativeOperand_sampleGermCopies
    (sources : AtomicFrameCohortConcretePlanSources P)
    {Core : PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point}
    (member : Core = X.packet.core ∨ P.Contains Core)
    (sign : Bool) (α : PacketLabel H.scaleCount)
    (old new : FlagLift H.signature) (x : ComplexSpace (H.ordinaryCount + H.freeCount)) :
    SampleGermCopies (Core.raw sign α) old new x := by
  rcases member with rfl | ⟨i, rfl⟩
  · exact sampleGermCopies_of_rawRepresentativeCopies
      (sources.raw_representative_copies sign α) old new x
  · apply sampleGermCopies_of_rawRepresentativeCopies
    have core := (P.member_core i).trans (sources.original_core i).symm
    rw [core]
    exact (sources.original i).trace.raw_representative_copies (sources.original i).origin sign α

#print axioms cohortNativeOperand_sampleGermCopies

end Hilbert16.FramePolynomial.ChartRoomAssembly
