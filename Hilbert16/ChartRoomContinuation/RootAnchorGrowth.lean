import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.ChartRoomContinuation.MatchingCoveredGrowth
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.ChartRoomContinuation.RetainedInputCoverage
import Hilbert16.ChartRoomContinuation.RetargetedResponseGrowth
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.Retest.FormalArray
/-! # Growth on the prescribed chart anchor families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination

private theorem request_extends_itself {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b) :
    LaterRequestExtension R R :=
  ⟨R.refines_refl, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl,
    fun _ h hn => (hn h).elim, fun _ h _ => h⟩

private theorem room_fits_same_request {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    OrdinaryRoomFits C (R.withRoom R.ordinary) R := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign label terminal new
    rcases new with ⟨h, hn⟩ | ⟨u, h, hn, _⟩ | ⟨t, h, hn, _⟩
    · exact (hn h).elim
    · exact (hn h).elim
    · exact (hn h).elim
  · intro U h hn
    exact (hn h).elim
  · intro U new
    rcases new with ⟨t, h, hn, _⟩ | ⟨label, h, hn, _⟩ | ⟨use, h, hn, _⟩
    · exact (hn h).elim
    · exact (hn h).elim
    · exact (hn h).elim

/-- The anchor sequence of a chart working request has a differentiated family
with the datum's growth bounds for all demands included in that request.
Produce at the working request as a public demand, then restrict the tests to
it at their original anchors. The second plan keeps the target box because
there are no new ordinary domain requirements to fit.
Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:34–77,288–310`. -/
theorem chartFramePacket_anchorFamily_growth
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (R : PacketRequest m n k b)
    (targets : PacketTargets P.core (P.data.plan R).working) :
    let W := (P.data.plan R).working
    ∃ (I : IndependentAnchorTests targets (P.data.plan R).comparisons)
      (native : ℕ → P.data.availability.History),
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      (∀ q, ChartTestRooms E (I.family.test q) ∧
        ChartFrameBackgroundEvaluation E P.regular (I.evaluation q)) ∧
      (∀ q, ∃ T : PacketTest F n b (P.data.plan W).working,
        (P.data.availability.state (native q)).request = (P.data.plan W).working ∧
        HEq ((P.data.availability.state (native q)).family.test ()) T ∧
        I.family.test q = retainedInputTest T (P.data.plan W).refines ∧
        ((P.data.availability.state (native q)).evaluation ()).lift = (I.evaluation q).lift) ∧
      ∀ L, L.Refines W →
        PacketLabelGrowth I.family I.evaluation L (P.data.uniform_forward_anchors.growthBound L) := by
  let W := (P.data.plan R).working
  let refines := (P.data.plan W).refines
  have room : (P.data.plan W).working.ordinary = W.ordinary :=
    P.plan_keeps R W (request_extends_itself W) Subset.rfl (room_fits_same_request P.core W)
  let nextTargets : PacketTargets P.core (P.data.plan W).working :=
    { targets with
      ordinary_range := fun q => by
        rw [room]
        exact targets.ordinary_range q }
  obtain ⟨I, _, _, _, _, growth, native, nativeData⟩ :=
    P.data.uniform_forward_anchors.produce W nextTargets
  obtain ⟨B, base, tests, threshold, bandLift, original, growthB⟩ :=
    exists_retainedInputFamily_growth_with_evaluation I.family I.evaluation refines
  have baseCoverage : PacketFamilyCoverage B base :=
    PacketFamilyCoverage.retainedInput refines tests threshold original I.coverage
  have chart (q : ℕ) : ChartTestRooms E (B.test q) := by
    obtain ⟨request, test, _, _⟩ := nativeData q
    have old := ChartDispersal.chartTestRooms_of_heq request test (P.states (native q)).2.1
    rw [congrFun tests q]
    exact RequestBoundsRestriction.chartRooms_weaken refines old
  have cover : B.Covers (P.data.plan R).comparisons := by
    rw [P.comparisons R]
    intro e he
    cases he
  choose seed seedLift seedChart using fun q : ℕ => ControlledResponse.fill_frame_backgrounds P (base q)
  obtain ⟨evaluation, ⟨bounds⟩, evalLift, evalChart⟩ :=
    P.chart_bounds R ℕ B cover chart seed seedChart
  have evalBase (q : ℕ) : (evaluation q).lift = (base q).lift :=
    (evalLift q).trans (seedLift q)
  have oldLift (q : ℕ) : (evaluation q).lift = (I.evaluation q).lift :=
    (evalBase q).trans (bandLift q)
  let I' : IndependentAnchorTests targets (P.data.plan R).comparisons :=
    { subsequence := I.subsequence
      strictMono := I.strictMono
      family := B
      evaluation := evaluation
      comparisons := cover
      coverage := PacketFamilyCoverage.of_bounds bounds.toUniformPacketBounds
      anchor_input := by
        intro q
        rw [congrFun tests q]
        exact I.anchor_input q
      anchor_room := by
        intro q sign
        rw [congrFun tests q]
        apply (I.family.test q).mem_weaken_domain refines (I.anchor_room q sign)
        change (I.family.test q).workingAnchor - W.backstep <
          (I.family.test q).workingAnchor
        exact sub_lt_self (I.family.test q).workingAnchor W.backstep_positive
      anchor_lift := by
        intro q sign
        rw [oldLift q]
        exact I.anchor_lift q sign
      anchors_far := by
        intro e he
        have paths : (fun q => e.1.eval (B.test q).path (B.test q).workingAnchor) =
            fun q => e.1.eval (I.family.test q).path (I.family.test q).workingAnchor := by
          funext q
          rw [congrFun tests q]
          rfl
        rw [paths]
        exact I.anchors_far e (threshold ▸ he)
      threshold_clockFree := fun e he => I.threshold_clockFree e (threshold ▸ he) }
  refine ⟨I', native, ⟨bounds⟩, fun q => ⟨chart q, evalChart q⟩, ?_, ?_⟩
  · intro q
    obtain ⟨req, test, lift, _⟩ := nativeData q
    exact ⟨I.family.test q, req, test, congrFun tests q, lift.trans (oldLift q).symm⟩
  · intro L demand
    have old := labelGrowth_of_growthExtensions P.data.uniform_forward_anchors.growthBound_sameShape
      growth demand
    exact labelGrowth_of_matching_covered_lifts (P.data.plan R) B evaluation base evalBase L
      demand.growthDemand (PacketFamilyCoverage.of_bounds bounds.toUniformPacketBounds)
      baseCoverage (growthB L _ old)

#print axioms chartFramePacket_anchorFamily_growth

end Hilbert16.InversePackets.DatumEstimates
