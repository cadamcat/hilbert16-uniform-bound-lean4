import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-! # Dispersals in a chart frame

The data of a chart dispersal read by the chart path supply, for an arbitrary packet core in the
chart frame of an extension `E`: finite request plans, their coherence, planned responses, bounds,
growth, single-test coverage of the planned chart tests, and the evaluation of covered chart tests
by the frame formulas. A chart dispersal is the case of the core of a raw jet; a joint frame context
is the case of a context core with the item lists of finitely many member cores. The members of the
frame are cores evaluated along the same tests: each controlled family of chart-room tests of a
planned request is covered by every member beyond one threshold, and covered chart tests have
member evaluations with the band lifts.
Source: `02-flags.tex:288–774`; `03-separation.tex:62–205,1211–1287`; `04-calculus.tex:34–158`;
`11-counting.tex:838–871`. -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A dispersal in the chart frame of `E`: a core with frame data, finite request plans and the
estimates that the chart path supply reads, and finitely many member cores covered on the
controlled chart families of the planned requests.
Source: `02-flags.tex:288–774`; `03-separation.tex:62–205,1146–1162,1211–1287`;
`04-calculus.tex:34–158,223–241,288–304`; `11-counting.tex:838–871`. -/
structure FrameDispersal (E : FlagChartExtension C) where
  core : PacketCore (FlagLift F) F n b
  regular : FlagChartRegular E
  nodes_pos : 0 < m
  freeDomain : Set (Space k)
  freeDomain_inside : freeDomain ⊆ C.freeDomain
  reference_free : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ freeDomain
  core_freeDomain : core.freeDomain = freeDomain
  ordinaryDomain_frame : core.ordinaryDomain = Metric.ball b E.radius
  realLift_frame : core.realLift = fun _ => none
  scale_identity : ∀ x hx i, Real.exp (core.realLogarithm x hx i).value.re = C.scale x i
  background_identity : ∀ x hx i,
    (core.realBackground x hx i).value = (C.background (fun j => x (Fin.castAdd k j)) i : ℂ)
  logarithm_frame : core.logarithm = fun _ _ i => flagFrameLogarithm E regular i
  backgroundAtlas_frame : core.backgroundAtlas = flagFrameBackgroundAtlas E regular
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R
  plan_joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins
  ordinary_room : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger →
    t ∈ core.ordinaryDomain
  ordinary_chart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain
  /-- The closed ordinary room of every plan lies in the domain of the
  background coefficients. Source: 04-calculus.tex:46–53,141–158. -/
  ordinary_chart_closure : ∀ R, closure (plan R).working.ordinary.larger ⊆ E.domain
  coherenceOrder : ℕ
  coherence : PacketCoherence core coherenceOrder plan
  plan_comparisons : ∀ R, (plan R).comparisons = []
  plan_later : ∀ O R, LaterRequestExtension O R → LaterRequestExtension O (plan R).working
  plan_keeps : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
    R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
    OrdinaryRoomFits core ((plan R₀).working.withRoom R'.ordinary) R' →
    (plan R').working.ordinary = R'.ordinary
  plan_fits : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
    R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
    OrdinaryRoomFits core ((plan R₀).working.withRoom R'.ordinary) R' →
    OrdinaryRoomFits core ((plan R₀).working.withRoom R'.ordinary) (plan R').working
  growthBound : PacketRequest m n k b → ℝ
  growthBound_sameShape : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
    growthBound R = growthBound R'
  familyRooms : ∀ (R : PacketRequest m n k b) (ι : Type),
    ControlledPacketTests F b (plan R).working ι → Prop
  planned : PlannedResponsesOn core plan familyRooms growthBound
  chart_bounds : ChartFrameFamilyBounds E regular core plan
  growthJetOrder : ℕ
  plan_growthJetOrder : ∀ R, growthJetOrder ≤ (plan R).working.jetOrder
  growthSideWeight : ℝ
  plan_growthSideWeight : ∀ R, growthSideWeight ≤ (plan R).working.minimumSideWeight
  /-- A fixed ordinary box containing every planned ordinary room. -/
  coverageBox : Set (ComplexSpace n)
  coverageBox_open : IsOpen coverageBox
  coverageBox_germ : (fun j => (b j : ℂ)) ∈ coverageBox
  plan_coverageBox : ∀ R, (plan R).working.ordinary.larger ⊆ coverageBox
  growth : ChartFrameLabelGrowth E regular core coverageBox growthJetOrder growthSideWeight growthBound
  /-- One common coverage threshold for a controlled family of each planned request. -/
  family_coverage : ∀ (R : PacketRequest m n k b) {ι : Type}
      (Tf : ControlledPacketTests F b (plan R).working ι),
      (∀ i, ChartTestRooms E (Tf.test i)) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ i, ChartRawCovered core.toPacketAtlas (Tf.test i) H
  /-- Coverage for tests with common finite ordinary, background and free-path controls. -/
  coverage : ∀ (R : PacketRequest m n k b) (M : ℝ) (p : ℕ) (εm : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (plan R).working,
          Hilbert16.MixedLayers.PacketTestControls E.background coverageBox M p εm T →
          ChartTestRooms E T →
          ChartRawCovered core.toPacketAtlas T H
  /-- Covered chart tests in the chart domain have chart-frame evaluations with the band lifts. -/
  chart_evaluation : ∀ {W : PacketRequest m n k b}, W.ordinary.larger ⊆ E.domain →
    ∀ (t : PacketTest F n b W) {U : Set ℂ} (hU : IsOpen U)
      (hf : AnalyticOnNhd ℂ t.ordinary.value U),
    (∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z) →
    (∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf) →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) →
    ∀ (H : RateThreshold m), ChartRawCovered core.toPacketAtlas t H →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) →
    ∃ Ev : PacketEvaluation core t, Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartFrameBackgroundEvaluation E regular Ev
  /-- The member cores of the frame. -/
  Member : Type
  member : Member → PacketCore (FlagLift F) F n b
  /-- Every controlled family of chart-room tests of a planned request is covered by every member
  beyond one threshold for the family. -/
  member_cover : ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι), (∀ i, ChartTestRooms E (T.test i)) →
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H
  /-- Covered chart tests in the chart domain have member evaluations with the band lifts. -/
  member_evaluation : ∀ (c : Member) {W : PacketRequest m n k b} (t : PacketTest F n b W),
    (∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain) →
    ∀ {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U),
    (∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z) →
    (∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf) →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) →
    ∀ (H : RateThreshold m), ChartRawCovered (member c).toPacketAtlas t H →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) →
    ∃ Ev : PacketEvaluation (member c) t, Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartFrameBackgroundEvaluation E regular Ev
  /-- The chart of the dispersal: its real room, its real backgrounds and the bound of the side powers.
  Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:36–57,223–241`. -/
  carrier : FamilyCarrier core
  /-- The source request's earlier admission is kept by the dispersal. -/
  familyReserve : PacketRequest m n k b → ℝ
  familyReserve_nonnegative : ∀ R, 0 ≤ familyReserve R
  /-- The family rooms hold on the literal reading of the admitted reference. -/
  familyRooms_angular : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι), FamilyAdmittedAt carrier A (familyReserve R) →
    (∀ i, PacketFlagEvaluation core (A.test i)) → familyRooms R ι A

/-- A request named by a recorded plan lies in the frame's fixed ordinary box. -/
theorem FrameDispersal.request_in_coverageBox {E : FlagChartExtension C} (X : FrameDispersal E)
    {R R₀ : PacketRequest m n k b} (h : R = (X.plan R₀).working) :
    R.ordinary.larger ⊆ X.coverageBox := by
  rw [h]
  exact X.plan_coverageBox R₀

end Hilbert16.RawPackets
