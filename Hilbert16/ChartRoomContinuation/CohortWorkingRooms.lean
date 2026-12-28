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
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.CohortInterpolationPlan
import Hilbert16.ChartRoomContinuation.InterpolatedMemberChartRange
import Hilbert16.ChartRoomContinuation.WorkingChartRooms
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # The angular chart rooms of selected cohort tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

/-- The cohort's selected bands retain the sampled rooms and lie in the
canonical logarithm region of the selected path.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,223–241,695–817`. -/
def CohortChartSelection : Prop :=
  ∀ {a n m extra s : ℕ} {S : OpenSystem a n m}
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
      (fun e => L.growthBound (index e)) L.contextGrowthBound),
  AtomicFrameCohortConcretePlanSources P →
  PlannedResponseStartRestrictions X.packet.data →
  let D := atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
  let valid := atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit
  ∀ (R Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
    FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P) prepare refines
      W L prepareWords A index hindex p Z fit R Q → ∀ (κ : Type)
    (B : ControlledPacketTests _ H.point (D.plan Q).working κ)
    (Ev : ∀ i, PacketEvaluation _ (B.test i)),
    valid.accepts Q κ B Ev → B.Covers (D.plan Q).comparisons → FixedChartRooms X.extension B.test →
    OrdinaryTaylorControl B (D.plan Q).working.taylorOrder →
    ∀ atoms, D.coherenceOrder ≤ (D.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) B Ev atoms μ fun K points =>
      ∃ B' : ControlledPacketTests _ H.point (D.plan R).working κ,
        SelectedRooms X.extension B B' points K ∧
        ∀ i sign j z, z ∈ ((B'.test i).geometry.room sign j).domain →
          ChartLogRegion (B'.test i).path j z

/-- The cohort can use the selected rooms on its actual contextual plan. -/
theorem atomicFramePayload_selected_chart_rooms : CohortChartSelection := by
  intro a n m extra s S G sequence T presentation H X P hstates prepare refines ι W L prepareWords A index
    hindex p Z fit _sources _restrictions D _valid R Q ready κ B Ev _accepts _cover rooms taylor atoms _order μ
  have positive : 0 < H.scaleCount := Nat.zero_lt_of_lt X.packet.core.firstBand.isLt
  obtain ⟨comparisons, realInside⟩ :=
    atomicFramePayload_working_interpolation_conditions P hstates prepare refines W L prepareWords A index hindex p Z fit R
  obtain ⟨constant, threshold, supported, family⟩ :=
    selectedRooms_of_working_chart_plan X.extension D R Q positive ready.1 comparisons realInside
      B Ev rooms taylor atoms μ
  refine ⟨constant, threshold, supported, ?_⟩
  intro points past small late tested incident nonreal angular inside
  obtain ⟨B', out, _, logs⟩ := family points past small late tested incident nonreal angular inside
  exact ⟨B', out, logs⟩

#print axioms atomicFramePayload_selected_chart_rooms

end Hilbert16.FramePolynomial.ChartRoomAssembly
