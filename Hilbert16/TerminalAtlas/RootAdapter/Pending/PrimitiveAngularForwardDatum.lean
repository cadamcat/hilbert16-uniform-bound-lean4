import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveRateGapInput
/-! # The angular-room scope of a numerical primitive datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {core : PacketCore Tag F n b}

/-- The chosen planned replies of a datum keep every join. -/
def PlannedRepliesKeepJoins (D : PacketData core) : Prop :=
  ∀ R ι A covers rooms seed, (D.planned_response R ι A covers rooms seed).KeepsJoins

/-- Candidate planned replies keep the finite cuts and growth constants.
On cap- and Taylor-controlled families they have the common numerical
window and loss bounds. -/
def NumericalPlannedResponsesOn
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (familyRooms : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (plan R).working ι → Prop)
    (growthBound : PacketRequest m n k b → ℝ) (keep : Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι),
    A.Covers (plan R).comparisons → familyRooms R ι A →
    ∀ seed : (∀ i, PacketFlagEvaluation core (A.test i)),
    ∃ O : FlagPacketResponse A seed,
      (∀ t ht, (O.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (O.bounds.background_transition l sign j t ht matchAt).truncation =
        (plan R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth O.family O.evaluation L (growthBound L)) ∧
      (keep → O.KeepsJoins) ∧
      (FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A (plan R).working.taylorOrder) →
        ∃ H, CommonFar A H ∧ ResponseAtTargets O H ∧ ResponseSourceLosses O)

/-- Numerical planned replies using the datum's finite controls and room admission. -/
def NumericalPlannedReplies (D : PacketData core) : Prop :=
  NumericalPlannedResponsesOn D.plan D.familyRooms D.uniform_forward_anchors.growthBound (PlannedRepliesKeepJoins D)

/-- Keep the original plans, admissions, histories and control constants
while selecting the replies supplied by the numerical construction. -/
def packetDataOfNumericalReplies (D : PacketData core) (numerical : NumericalPlannedReplies D) :
    PacketData core :=
  { D with
    planned_response := fun R ι A covers rooms seed => (numerical R ι A covers rooms seed).choose
    planned_transition := fun R ι A covers rooms seed =>
      (numerical R ι A covers rooms seed).choose_spec.1
    planned_background := fun R ι A covers rooms seed =>
      (numerical R ι A covers rooms seed).choose_spec.2.1
    planned_growth := fun R ι A covers rooms seed =>
      (numerical R ι A covers rooms seed).choose_spec.2.2.1 }

theorem plannedRepliesKeepJoins_of_numericalReplies (D : PacketData core)
    (numerical : NumericalPlannedReplies D) (keeps : PlannedRepliesKeepJoins D) :
    PlannedRepliesKeepJoins (packetDataOfNumericalReplies D numerical) :=
  fun R ι A covers rooms seed => (numerical R ι A covers rooms seed).choose_spec.2.2.2.1 keeps

theorem fullForwardData_of_numericalReplies (D : PacketData core)
    (plans : ∀ R, PlanRateGap (D.plan R).toQuantitativePacketPlan)
    (numerical : NumericalPlannedReplies D) :
    FullForwardData (packetDataOfNumericalReplies D numerical) :=
  ⟨plans, fun R ι A covers rooms seed => (numerical R ι A covers rooms seed).choose_spec.2.2.2.2⟩

variable {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}
  {X : ChartDispersal input word array E} {Q : ChartFramePacket input word E' V}

private theorem selectedSource_growth (Y : ChartDispersal input word array E')
    (W : PacketRegimeWitness Y.core) :
    let D := Y.suppliedFreePacketDataOf W
    AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound := by
  let D := Y.suppliedFreePacketDataOf W
  have metadata := Y.suppliedFreePacketDataOf_chartMetadata W
  change AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound
  rw [metadata.2.1]
  intro h L refines
  let state := D.availability.state h
  obtain ⟨background, rooms, R, request⟩ := metadata.2.2.2.2.2 h
  have order : Y.growthJetOrder ≤ state.request.jetOrder := by
    change Y.growthJetOrder ≤ (D.availability.state h).request.jetOrder
    rw [request]
    exact Y.plan_growthJetOrder R
  have weight : Y.growthSideWeight ≤ state.request.minimumSideWeight := by
    change Y.growthSideWeight ≤ (D.availability.state h).request.minimumSideWeight
    rw [request]
    exact Y.plan_growthSideWeight R
  exact Y.growth state.request Unit state.family state.evaluation L order weight
    (fun i => by cases i; exact rooms) (fun i => by cases i; exact background)
    refines.growthDemand (.of_full refines.growthDemand (.of_bounds state.bounds.toUniformPacketBounds))

private theorem datum_forwardReceipts_of_eq
    {core' : PacketCore Tag F n b} {D : PacketData core} {D' : PacketData core'}
    (same : core = core') (data : HEq D D')
    (receipts : (∀ R, PlanRateGap (D'.plan R).toQuantitativePacketPlan) ∧
      CertifiedFamilyStartRestrictions D'.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D'.uniform_forward_anchors ∧
      AvailabilityLabelGrowth D'.availability D'.uniform_forward_anchors.growthBound) :
    (∀ R, PlanRateGap (D.plan R).toQuantitativePacketPlan) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound := by
  subst core'
  rwa [eq_of_heq data]

/-- The selected trace retains the source's plans and the receipts for its stored histories. -/
theorem selectedDatum_forwardReceipts (trace : ChartFrameCohortPlanTrace X Q) :
    (∀ R, PlanRateGap (Q.data.plan R).toQuantitativePacketPlan) ∧
      CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      AvailabilityLabelGrowth Q.data.availability Q.data.uniform_forward_anchors.growthBound := by
  let Y := trace.selectedDatum.choose
  let W := trace.selectedDatum.choose_spec.2.2.2.2.choose
  obtain ⟨sameCore, sameDatum⟩ := trace.selectedDatum.choose_spec.2.2.2.2.choose_spec
  obtain ⟨starts, rebase⟩ := Y.suppliedFreePacketDataOf_sourceRetention W
  have plan := (Y.suppliedFreePacketDataOf_chartMetadata W).1
  refine datum_forwardReceipts_of_eq sameCore sameDatum ⟨?_, starts, rebase, selectedSource_growth Y W⟩
  intro R e member
  change e ∈ ((Y.suppliedFreePacketDataOf W).plan R).comparisons at member
  simp only [plan, Y.plan_comparisons, List.not_mem_nil] at member

/-- The realization reader can choose any same-core datum with the fixed
request plans and the original historical controls. -/
def SameCoreForwardDatum (Q : ChartFramePacket input word E' V) : Prop :=
  ∃ P : ChartFramePacket input word E' V,
    P.core = Q.core ∧ HEq P.data.plan Q.data.plan ∧
    HEq P.data.availability Q.data.availability ∧
    HEq P.data.uniform_forward_anchors Q.data.uniform_forward_anchors ∧
    P.growthBound = Q.growthBound ∧
    CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors ∧
    AvailabilityLabelGrowth P.data.availability P.data.uniform_forward_anchors.growthBound ∧
    FullForwardData P.data

#print axioms NumericalPlannedReplies
#print axioms selectedDatum_forwardReceipts
end Hilbert16.CleanRoom
