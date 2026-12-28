import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryChartTestFamily
import Hilbert16.ChartRoomContinuation.ChartFramePreparedEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-! # A common frame response on the auxiliary angles -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {ι : Type}

/-- The selected frame can ask for a single response from auxiliary rooms
at all angles of a fixed interval, keeping the request's label-growth shape.
Source: `03-separation.tex:91–147` and `04-calculus.tex:46–77,95–109,288–304`. -/
structure AuxiliaryChartResponseFamily (P : ChartFramePacket A word E V)
    (J : PacketRequest m n k b) {W : PacketRequest m n k b} (T : ControlledPacketTests F b W ι)
    (i : ι) (θ : ℝ) where
  request : PacketRequest m n k b
  shape : request.SameGrowthShape J
  tests : ControlledPacketTests F b (P.data.plan request).working (AuxiliaryChartHalfAngles m θ)
  covers : tests.Covers (P.data.plan request).comparisons
  admitted : P.data.familyRooms request (AuxiliaryChartHalfAngles m θ) tests
  seed : ∀ e, PacketEvaluation P.core (tests.test e)
  lifts : ∀ e, (seed e).lift = fun _ j => flagBandLift (T.test i).path j
  threshold : tests.threshold = T.threshold
  cut : ℝ
  start : ∀ e, (tests.test e).geometry.commonStart = cut
  path : ∀ e, (tests.test e).path = (T.test i).path
  input : ∀ e, (tests.test e).input = (T.test i).input
  epsilon : ∀ e, (tests.test e).geometry.epsilon = fun j => 2 * e.val j
  determination : ∀ e sign j,
    HEq ((tests.test e).geometry.determination sign j) ((T.test i).geometry.determination sign j)
  /-- The auxiliary request retains every join, so its response keeps the auxiliary angles. -/
  joins : ∀ j, j ∈ (P.data.plan request).working.retainedJoins

variable {P : ChartFramePacket A word E V} {J W : PacketRequest m n k b}
  {T : ControlledPacketTests F b W ι} {i : ι} {θ : ℝ}

/-- The response is chosen before any one of the auxiliary angles is read. -/
def AuxiliaryChartResponseFamily.response (U : AuxiliaryChartResponseFamily P J T i θ) :
    PacketResponse U.tests U.seed :=
  P.data.planned_response U.request _ U.tests U.covers U.admitted (fun e => (U.seed e).flag)

/-- One threshold and one forward column suffice for all auxiliary members
of the response, because the seeds share their free path and cut. -/
theorem AuxiliaryChartResponseFamily.response_cut (U : AuxiliaryChartResponseFamily P J T i θ) :
    ∃ S : ℝ, ∀ e, (U.response.family.test e).geometry.commonStart < S := by
  have ready : ∀ᶠ u in atTop, U.response.threshold.Ready (T.test i).path u := by
    apply RateThreshold.eventually_ready
    intro r hr
    obtain ⟨v, hv, eq⟩ := U.response.threshold_expressions r hr
    rw [eq]
    exact T.comparisons_diverge i v (U.threshold ▸ hv)
  obtain ⟨s, hs⟩ := eventually_atTop.mp ready
  let S := max s U.cut + 1
  have past : U.cut < S := by dsimp [S]; linarith [le_max_right s U.cut]
  have late : s ≤ S := by dsimp [S]; linarith [le_max_left s U.cut]
  refine ⟨S, fun e => ?_⟩
  have floor : (U.tests.test e).workingAnchor - (P.data.plan U.request).working.backstep < S := by
    rw [← (U.tests.test e).geometry_backstep, U.start e]
    exact past
  have ray := U.response.full_forward_ray e S floor ((U.path e).symm ▸ hs S late) true
  exact ((U.response.family.test e).geometry.common_start true P.core.firstBand) ▸
    (show ((U.response.family.test e).geometry.room true P.core.firstBand).start < S by
      simpa only [Complex.ofReal_re] using ray.1)

/-- Varying the allowed angles of the public request leaves the exact growth
bound of a label-growth shape unchanged. -/
theorem AuxiliaryChartResponseFamily.growth (U : AuxiliaryChartResponseFamily P J T i θ)
    (L : PacketRequest m n k b) (demand : L.Refines J) :
    PacketLabelGrowth U.response.family U.response.evaluation L
      (P.data.uniform_forward_anchors.growthBound L) := by
  let L' := { U.request with
    labels := L.labels
    domainUses := L.domainUses
    transitions := L.transitions
    derivatives := L.derivatives
    derivatives_sublist := L.derivatives_sublist }
  have shape : L.SameGrowthShape L' := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨labels, _, derivatives, uses, _, _, transitions, _, _, _, _, _, _, _⟩ := demand
  have labels' : L.labels ⊆ U.request.labels := U.shape.1.symm ▸ labels
  have derivatives' : L.derivatives ⊆ U.request.derivatives := U.shape.2.2.2.symm ▸ derivatives
  have uses' : ∀ v ∈ L.domainUses, v ∈ U.request.domainUses := by
    intro v hv
    rw [U.shape.2.1]
    exact uses v hv
  have transitions' : ∀ q ∈ L.transitions, q ∈ U.request.transitions := by
    intro q hq
    rw [U.shape.2.2.1]
    exact transitions q hq
  have refines : L'.Refines U.request :=
    ⟨labels', Finset.Subset.rfl, derivatives', uses', le_rfl, fun _ => le_rfl, transitions',
      Finset.Subset.rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  have extension : L'.GrowthExtension U.request :=
    ⟨refines, rfl, derivatives', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have growth := P.data.planned_growth U.request _ U.tests U.covers U.admitted
    (fun e => (U.seed e).flag) L' extension
  rw [P.data.uniform_forward_anchors.growthBound_sameShape L' L shape.symm] at growth
  exact PacketLabelGrowth.of_sameShape shape growth

/-- The fixed chart supplies ordinary rooms and coverage for the full family
of auxiliary half-angles and hence one planned response for that family. -/
theorem chartFramePacket_exists_auxiliaryChartResponseFamily
    (P : ChartFramePacket A word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (B : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι B ↔ ∀ i, ChartTestRooms E (B.test i))
    (J : PacketRequest m n k b) {W₀ : PacketRequest m n k b} (T : ControlledPacketTests F b W₀ ι) (i : ι)
    (X : ChartPathContext E (T.test i).path (T.test i).ordinary.value)
    (oldDet : ∀ sign j, (T.test i).geometry.determination sign j =
      chartDetermination E (T.test i).path (T.test i).ordinary.value X.region X.region_open X.analytic)
    (floor θ : ℝ) (positive : 0 < θ) (half : θ ≤ 1 / 2) :
    Nonempty (AuxiliaryChartResponseFamily P J T i θ) := by
  let Q : PacketRequest m n k b := { J with
    retainedJoins := Finset.univ
    maximumJoinEpsilon := fun _ => 1
    maximumJoinEpsilon_positive := fun _ => by norm_num }
  let W := (P.data.plan Q).working
  have cap (j : Fin m) : 1 ≤ W.maximumJoinEpsilon j :=
    ((P.plan_joinControls Q).2.1 j (Finset.mem_univ _)).symm.le
  obtain ⟨B, S, _, threshold, controls⟩ :=
    X.exists_auxiliaryChartTestFamily T i oldDet W cap floor θ positive half
  obtain ⟨H, comparisons, raw⟩ := P.family_coverage Q B (fun e => (controls e).2.2.2.2.1)
  have shapes : ∀ e ∈ H.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases comparisons e he with ⟨j, log⟩ | ⟨j, l, order, gap⟩
    · obtain ⟨r, hr, repr⟩ := B.logarithm_comparisons j
      exact ⟨r, hr, log.trans repr.symm⟩
    · obtain ⟨r, hr, repr⟩ := B.gap_comparisons j l order
      exact ⟨r, hr, gap.trans repr.symm⟩
  have evaluation (e : AuxiliaryChartHalfAngles m θ) :
      ∃ Ev : PacketEvaluation P.core (B.test e),
        Ev.lift = fun _ j => flagBandLift (T.test i).path j := by
    obtain ⟨_, path, _, _, chart, _, _, inside, logs⟩ := controls e
    have ready : ∀ᶠ u in atTop, H.Ready (B.test e).path u := by
      apply RateThreshold.eventually_ready
      intro expr he
      obtain ⟨t, ht, eq⟩ := shapes expr he
      rw [eq]
      exact B.comparisons_diverge e t ht
    obtain ⟨Ev, _, _, _, _, lift, _⟩ := chartFramePacket_evaluation_eventually P (B.test e)
      (B.free_rules e) chart inside logs H (raw e) ready
    exact ⟨Ev, by rwa [path] at lift⟩
  choose Ev lift using evaluation
  exact ⟨{
    request := Q
    joins := fun j => by rw [(P.plan_joinControls Q).1]; exact Finset.mem_univ j
    shape := ⟨rfl, rfl, rfl, rfl⟩
    tests := B
    covers := by rw [P.comparisons Q]; simp [ControlledPacketTests.Covers]
    admitted := (admission Q _ B).mpr (fun e => (controls e).2.2.2.2.1)
    seed := Ev
    lifts := lift
    threshold := threshold
    cut := S
    start := fun e => (controls e).1
    path := fun e => (controls e).2.1
    input := fun e => (controls e).2.2.2.1
    epsilon := fun e => (controls e).2.2.2.2.2.1
    determination := fun e => (controls e).2.2.2.2.2.2.1 }⟩

#print axioms chartFramePacket_exists_auxiliaryChartResponseFamily
#print axioms AuxiliaryChartResponseFamily.response_cut
#print axioms AuxiliaryChartResponseFamily.growth

end Hilbert16.FramePolynomial.ChartRoomAssembly
