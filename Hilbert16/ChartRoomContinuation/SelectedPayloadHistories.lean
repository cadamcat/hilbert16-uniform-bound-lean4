import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.MixedBoundsFromRuns
import Hilbert16.ChartRoomContinuation.SeededPayloadGrowthSupply
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.AtomicFrameSeedContinuation
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Histories on the selected polynomial payload family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalAtlas.InitialChartData

open private retainedRoom from Hilbert16.ChartRoomContinuation.Assembly

private theorem frameTestRetype_overlay {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S Q : PacketRequest m n k b} (T : PacketTest F n b (S.frameOverlay Q)) (h : S.Refines Q) :
    (frameTestRetype T).weaken (PacketRequest.frameOverlay_refines_right h) = T := by
  let base := frameTestRetype T
  refine AffineSupply.packetTest_eq rfl ?_ ?_ rfl
  · exact heq_of_eq (base.weaken_geometry_of_backstep (PacketRequest.frameOverlay_refines_right h) rfl)
  · change T.ordinary.weaken le_rfl = T.ordinary
    cases T
    rfl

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
local notation "Src" => atomicFramePayloadSource P
local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit

/-- The selected payload test has its prepared context and cohort seeds at the
same lifts. Reapplying the payload overlay registers that exact test and
carries the request growth bound through its later requests.
Source: `03-separation.tex:91–112,1211–1287`, `04-calculus.tex:245–313`. -/
theorem selectedPayloadHistory_of_admitted
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions D)
    (R : Req) {κ : Type} (B : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ)
    (Ev : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B.test i))
    (admitted : (Admission).accepts R κ B Ev)
    (selected : ∀ i, initialChartRetainedTestRoom X.extension (B.test i))
    (half : ∀ i j, (B.test i).geometry.epsilon j ≤ 1 / 2) :
    SelectedPayloadHistory Datum B Ev := by
  let K := (framePolyPayloadControlPlan A p Z R).working
  let Q := framePolyPayloadContextRequest A p Z prepare src R
  let O := ((D).plan Q).working
  let family := frameTestsRetype (S := K) (Q := O) B
  obtain ⟨context, background, lift, members⟩ := admitted
  have covers : family.Covers ((D).plan Q).comparisons := by
    simp [ControlledPacketTests.Covers, X.comparisons]
  have retained (i : κ) : initialChartRetainedTestRoom X.extension (family.test i) := selected i
  obtain ⟨state, origin⟩ := P.seedStates_of_family family context covers
    (fun i => (retained i).1) background half (fun i => (retained i).2) members
  let Stored := AtomicFrameCohortSeedState P
  have closed : ContinuationClosed X.packet.core Stored := by
    intro old holds next later
    exact P.seedState_continue sources restrictions old holds.1 next later
  obtain ⟨supply, history, growth, receipt⟩ :=
    framePolyPayload_growthHistories_of_seededFamily D hstates Src prepare refines W L prepareWords
      A index hindex p Z fit Stored closed (fun _ holds => holds.2.1)
      (fun _ holds => holds.seeds) R family context state
      (fun i => (origin i).1) (fun i => (origin i).2.1)
      (fun i => (origin i).2.2.1) (fun i => (origin i).2.2.2)
  let joint := framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
    (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
  have ref : K.Refines O :=
    framePolyPayloadControl_refines_context D A p Z prepare src refines joint.2.1 R
  refine ⟨supply, history, growth, fun i => ?_⟩
  obtain ⟨request, test, exactLift⟩ := receipt i
  exact ⟨request, test.trans (heq_of_eq (frameTestRetype_overlay (B.test i) ref)),
    exactLift.trans (lift i)⟩

end Atomic

/-- The sample calculation and the canonical path estimates register the
chosen polynomial payload tests with their actual lifts and growth.
Source: `03-separation.tex:91–112,1211–1287`, `04-calculus.tex:245–313,695–817`. -/
theorem payloadSamplesWithHistories_of_admission (estimates : InterpolatedPathEstimates)
    (payload : CohortSampleAdmissions) : PayloadSamplesWithHistories := by
  intro a n m extra s S G sequence T presentation H X P hstates prepare refines ι W L prepareWords A index
    hindex p Z fit sources restrictions Datum Admission R Q ready κ B Ev accepts cover rooms taylor atoms order μ
  obtain ⟨K, threshold, supported, selectFamily⟩ :=
    payload P hstates prepare refines W L prepareWords A index hindex p Z fit sources restrictions
      R Q ready κ B Ev accepts cover rooms taylor atoms order μ
  refine ⟨K, threshold, supported, ?_⟩
  intro points past small late domains atomsOld nonreal angular inside
  obtain ⟨B', Fv, out, sample, valid⟩ :=
    selectFamily points past small late domains atomsOld nonreal angular inside
  have retained (i : κ) : initialChartRetainedTestRoom X.extension (B'.test i) := by
    obtain ⟨I⟩ := out.interpolated i
    exact retainedRoom estimates ⟨H.coordinates.flag, H.coordinates.flag_saturated⟩ B' i (out.rooms.1 i) I
  exact ⟨B', Fv, out, sample, valid,
    selectedPayloadHistory_of_admitted P hstates prepare refines W L prepareWords A index hindex p Z fit
      sources restrictions R B' Fv valid retained out.half⟩

/-- Selected payload samples provide the exact cohort continuation. -/
theorem cohortChartRoomContinuation_of_admission
    (payload : CohortSampleAdmissions) : CohortChartRoomContinuation :=
  cohortChartRoomContinuation_of_samplesWithHistories
    (payloadSamplesWithHistories_of_admission interpolatedPathEstimates payload)

#print axioms selectedPayloadHistory_of_admitted
#print axioms payloadSamplesWithHistories_of_admission
#print axioms cohortChartRoomContinuation_of_admission

end Hilbert16.FramePolynomial.ChartRoomAssembly
