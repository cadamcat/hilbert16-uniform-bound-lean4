import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.CohortCanonicalSample
import Hilbert16.ChartRoomContinuation.CohortContinuedSample
import Hilbert16.ChartRoomContinuation.CohortOccurrenceRawSamples
import Hilbert16.ChartRoomContinuation.CohortWorkingRooms
import Hilbert16.ChartRoomContinuation.MixedBoundsFromRuns
import Hilbert16.ChartRoomContinuation.SampleRawGerms
import Hilbert16.ChartRoomContinuation.SelectedPayloadHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Assembling cohort lifts from the local recipes at their occurrences -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
  Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalAtlas.InitialChartData

open private retainedRoom assembleLift from Hilbert16.ChartRoomContinuation.Assembly

section Atomic

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
  (P : AtomicFrameCohort X)
  (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
  (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
    PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
  (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom X.packet.core)
  (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple X.packet.core s) (index : Fin s → ι)
  (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
  (fit : FramePolyPayloadLaterFit prepare A p Z
    (fun e => L.growthBound (index e)) L.contextGrowthBound)

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point
local notation "D" => X.packet.data
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit

local notation "Core" => framePolyPayloadCore A p Z

/-- Finite operand germs at the actual nonterminal raw occurrences of an
admitted test. Both evaluations use the fitted payload, and the independent
point lies in the continued chart logarithm domain.
Source: `04-calculus.tex:95–109,223–241,245–313,689–711,795–817`. -/
def CohortOccurrenceOperandGerms : Prop :=
    ∀ {R Q : Req} {κ : Type}
      {B : ControlledPacketTests H.signature H.point ((Datum).plan Q).working κ}
      {B' : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ}
      (old : ∀ i, PacketEvaluation Core (B.test i))
      (base : ∀ i, PacketEvaluation Core (B'.test i)),
      (Admission).accepts Q κ B old → (Admission).accepts R κ B' base →
      ∀ {points : κ → ℂ} {K : ComplexPathLiftControl},
      SelectedRooms («D» := Datum) X.extension B B' points K →
      (∀ i sign j, (base i).lift sign j = some (B'.test i).path) →
      ∀ i sign (j : Fin H.scaleCount) (α : Space j.val),
        (PacketAtom.raw (C := Core) sign ⟨j.castSucc, α⟩).OccursAt (B.test i) (points i) →
        points i ∈ (old i).domain sign ⟨j.castSucc, α⟩ →
        (B.test i).input (points i) ∈ flagLogDomain X.extension (some (B'.test i).path) →
        ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, ∀ e,
          SampleGermCopies ((A.core e).raw sign ⟨j.castSucc, β⟩)
            ((old i).lift sign j) ((base i).lift sign j) ((B.test i).input (points i))

/-- The selected chart rooms and the local operand germs at the requested
occurrences give a registered lift for the fitted cohort payload.
Source: `03-separation.tex:91–112,142–147,1211–1287`;
`04-calculus.tex:95–109,223–241,245–313,689–711,795–817`. -/
theorem atomicFramePayload_chartLifts_of_occurrenceOperands
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions D)
    (germs : CohortOccurrenceOperandGerms P hstates prepare refines W L prepareWords A index hindex p Z fit) :
    ChartRoomLifts Datum X.extension Admission
      (FramePolyPayloadReady D hstates (atomicFramePayloadSource P) prepare refines W L prepareWords A index hindex p Z fit) := by
  intro R Q ready κ B Ev accepts cover rooms taylor atoms order μ
  obtain ⟨K, threshold, supported, family⟩ :=
    atomicFramePayload_selected_chart_rooms P hstates prepare refines W L prepareWords A index hindex p Z fit
      sources restrictions R Q ready κ B Ev accepts cover rooms taylor atoms order μ
  refine ⟨K, threshold, supported, ?_⟩
  intro points past small late tested incident occurs nonreal angular inside
  obtain ⟨B', out, logs⟩ := family points past small late tested incident nonreal angular inside
  obtain ⟨base, baseAdmitted, marks, domain⟩ :=
    atomicFramePayload_evaluation_of_continuedChartRooms P hstates prepare refines W L prepareWords A index hindex
      p Z fit restrictions out logs
  have raw (i : κ) : RawSampleGerms (Ev i) (base i) atoms (points i) :=
    framePolyPayload_rawSampleGerms_of_occurring_operands A p Z (Ev i) (base i) atoms (occurs i)
      (fun sign j α owns covered =>
        germs Ev base accepts baseAdmitted out marks i sign j α owns covered (domain i (angular i)))
  obtain ⟨evaluation, sample, admission⟩ :=
    atomicFramePayload_sampleAtoms_of_selected_germs P hstates prepare refines W L prepareWords A index hindex
      p Z fit Ev base baseAdmitted out raw angular incident
  have retained (i : κ) : initialChartRetainedTestRoom X.extension (B'.test i) := by
    obtain ⟨I⟩ := out.interpolated i
    exact retainedRoom interpolatedPathEstimates ⟨H.coordinates.flag, H.coordinates.flag_saturated⟩
      B' i (out.rooms.1 i) I
  obtain ⟨supply, history, growth, agrees⟩ :=
    selectedPayloadHistory_of_admitted P hstates prepare refines W L prepareWords A index hindex p Z fit
      sources restrictions R B' evaluation admission retained out.half
  exact ⟨assembleLift out sample order supply history agrees, rfl, out.rooms, out.angles,
    admission, ⟨growth, out.bands⟩, out.zero, out.affine⟩

end Atomic

#print axioms atomicFramePayload_chartLifts_of_occurrenceOperands

end Hilbert16.FramePolynomial.ChartRoomAssembly
