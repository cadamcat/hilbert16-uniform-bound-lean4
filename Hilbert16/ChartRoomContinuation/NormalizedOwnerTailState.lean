import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.MatchingCoveredGrowth
import Hilbert16.ChartRoomContinuation.NormalizedOwnerTailFamily
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.ChartRoomContinuation.RetainedInputCoverage
import Hilbert16.ChartRoomContinuation.RetargetedResponseGrowth
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
/-! # Registering a chart state with growth on its full owner tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination

/-- Serve the output working request as a public demand of the prepared
response, then retarget its owner tail to the original output plan. The
state retains the path, band lifts and collar incidences.
Source: `03-separation.tex:91–147,1211–1287`, `04-calculus.tex:34–77,288–310`. -/
theorem chartFramePacket_ownerTailState
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (R Q : PacketRequest m n k b) (output : (P.data.plan R).working.Refines Q) {ι : Type}
    (T : ControlledPacketTests F b (P.data.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P.core (T.test i))
    (rooms : ∀ i, ChartTestRooms E (T.test i)) (coverage : PacketFamilyCoverage T Ev) (i : ι) :
    ∃ s : PacketPathState P.core, s.request = (P.data.plan R).working ∧
      ChartTestRooms E (s.family.test ()) ∧
      (s.evaluation ()).lift = (Ev i).lift ∧ (s.family.test ()).path = (T.test i).path ∧
      (s.family.test ()).ordinary.value = (T.test i).ordinary.value ∧
      (s.family.test ()).workingAnchor = (T.test i).workingAnchor ∧
      (s.family.test ()).geometry.epsilon = (T.test i).geometry.epsilon ∧
      (∀ sign j,
        HEq ((s.family.test ()).geometry.determination sign j) ((T.test i).geometry.determination sign j) ∧
        ((T.test i).geometry.room sign j).start ≤ ((s.family.test ()).geometry.room sign j).start ∧
        ((s.family.test ()).geometry.room sign j).good = ((T.test i).geometry.room sign j).good ∧
        ((s.family.test ()).geometry.room sign j).collar ⊆ ((T.test i).geometry.room sign j).collar) ∧
      ∀ L, L.Refines s.request →
        PacketLabelGrowth s.family s.evaluation L (P.data.uniform_forward_anchors.growthBound L) := by
  let J := (P.data.plan R).working
  let refines := output.trans (P.data.plan Q).refines
  have covers : T.Covers (P.data.plan Q).comparisons := by
    rw [P.comparisons Q]
    simp [ControlledPacketTests.Covers]
  let admit := (admission Q ι T).2 rooms
  let O : PacketResponse T Ev := P.data.planned_response Q ι T covers admit (fun i => (Ev i).flag)
  obtain ⟨B₀, E₀, chart, path, ordinary, anchor, _, lift₀, _, epsilon, _, _, _, _, _, _, _,
    retained, covered₀, ownerGrowth⟩ :=
    FlagPacketResponse.exists_ownerTailFamily O i (T.test i).workingAnchor (rooms i) coverage
      (P.planned_keeps Q ι T covers admit (fun i => (Ev i).flag))
  obtain ⟨B, base, tests, threshold, baseLift, original, retargetGrowth⟩ :=
    exists_retainedInputFamily_growth_with_evaluation B₀ E₀ refines
  have baseCoverage : PacketFamilyCoverage B base :=
    PacketFamilyCoverage.retainedInput refines tests threshold original covered₀
  have chartB (u : Unit) : ChartTestRooms E (B.test u) := by
    cases u
    rw [congrFun tests ()]
    exact RequestBoundsRestriction.chartRooms_weaken refines chart
  have coverB : B.Covers (P.data.plan R).comparisons := by
    rw [P.comparisons R]
    simp [ControlledPacketTests.Covers]
  choose seed seedLift seedChart using fun u : Unit =>
    ControlledResponse.fill_frame_backgrounds P (base u)
  obtain ⟨evaluation, ⟨bounds⟩, evalLift, _⟩ := P.chart_bounds R Unit B coverB chartB seed seedChart
  have evalBase (u : Unit) : (evaluation u).lift = (base u).lift :=
    (evalLift u).trans (seedLift u)
  let s : PacketPathState P.core := ⟨J, B, evaluation, bounds⟩
  refine ⟨s, rfl, chartB (), (evalBase ()).trans ((baseLift ()).trans lift₀), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (B.test ()).path = _
    rw [congrFun tests ()]
    exact path
  · change (B.test ()).ordinary.value = _
    rw [congrFun tests ()]
    exact congrArg OrdinaryTest.value ordinary
  · change (B.test ()).workingAnchor = _
    rw [congrFun tests ()]
    exact anchor
  · change (B.test ()).geometry.epsilon = _
    rw [congrFun tests ()]
    exact epsilon
  · intro sign j
    change HEq ((B.test ()).geometry.determination sign j) ((T.test i).geometry.determination sign j) ∧
      ((T.test i).geometry.room sign j).start ≤ ((B.test ()).geometry.room sign j).start ∧
      ((B.test ()).geometry.room sign j).good = ((T.test i).geometry.room sign j).good ∧
      ((B.test ()).geometry.room sign j).collar ⊆ ((T.test i).geometry.room sign j).collar
    rw [congrFun tests ()]
    obtain ⟨det, start, good, collar⟩ := retained sign j
    refine ⟨det, ?_, good, fun z hz => collar ((B₀.test ()).weaken_collar_subset refines hz)⟩
    rw [← start, (B₀.test ()).geometry.common_start sign j]
    exact (B₀.test ()).commonStart_le_weakenCut refines
  · intro L demand
    have grow := plannedResponse_growth_of_refines P.data Q T covers admit (fun i => (Ev i).flag)
      L (demand.trans output)
    exact labelGrowth_of_matching_covered_lifts (P.data.plan R) B evaluation base evalBase L
      demand.growthDemand (PacketFamilyCoverage.of_bounds bounds.toUniformPacketBounds)
      baseCoverage (retargetGrowth L _ (ownerGrowth L _ (demand.trans refines).growthDemand grow))

#print axioms chartFramePacket_ownerTailState

end Hilbert16.InversePackets.DatumEstimates
