import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.AuxiliaryChartTestFamily
import Hilbert16.ChartRoomContinuation.ChartFramePreparedEvaluation
import Hilbert16.ChartRoomContinuation.InterpolantContext
import Hilbert16.ChartRoomContinuation.MixedBoundsFromRuns
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
/-! # The input request's response on a selected chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates Hilbert16.LocalElimination
open scoped Topology

variable {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {ι : Type} {W : PacketRequest m n k b}

private theorem chartContext_congr_with_width
    {p : FreePath F} {f g : ℂ → ComplexSpace n} (h : f = g) (X : ChartPathContext E p f) :
    ∃ Y : ChartPathContext E p g, Y.region = X.region ∧ Y.width = X.width := by
  subst g
  exact ⟨X, rfl, rfl⟩

/-- All later finite chart estimates use the selected interpolation formula
on its original complete path. Source: `02-flags.tex:264–288,338–553,793–835`
and `04-calculus.tex:755–812`. -/
theorem chartFramePacket_exists_selected_context
    (P : ChartFramePacket A word E V) (B : ControlledPacketTests F b W ι) (i : ι)
    (I : InterpolatedMember E (B.test i)) :
    ∃ X : ChartPathContext E (B.test i).path (B.test i).ordinary.value, X.width = 4 ∧
      ∀ sign j, (B.test i).geometry.determination sign j =
        chartDetermination E (B.test i).path (B.test i).ordinary.value
          X.region X.region_open X.analytic := by
  obtain ⟨X, region, wide⟩ := chartInterpolant_context_of_estimates E I.formula
    I.bump_positive I.bump_le I.strip_width (B.test i).path (B.free_rules i)
    I.reference I.compact I.chart I.maps 4 le_rfl
    (interpolatedPathEstimates_of_saturated E B i I P.data.regime.flag_saturated)
  obtain ⟨Y, region', wide'⟩ := chartContext_congr_with_width I.value.symm X
  refine ⟨Y, wide'.trans wide, fun sign j => (I.determination sign j).trans ?_⟩
  exact chartDetermination_congr E (B.test i).path I.value.symm (region'.trans region).symm
    _ _ _ _

/-- The selected member has a late seed of the input request with its good
and side contours, independent inputs and canonical lift. Source:
`03-separation.tex:91–147` and `04-calculus.tex:46–77,95–109,288–304`. -/
structure RetainedChartResponse (P : ChartFramePacket A word E V)
    (Q : PacketRequest m n k b) (B : ControlledPacketTests F b W ι) (i : ι) where
  tests : ControlledPacketTests F b (P.data.plan Q).working Unit
  seed : PacketEvaluation P.core (tests.test ())
  covers : tests.Covers (P.data.plan Q).comparisons
  admission : P.data.familyRooms Q Unit tests
  threshold : tests.threshold = B.threshold
  path : (tests.test ()).path = (B.test i).path
  input : (tests.test ()).input = (B.test i).input
  lift : seed.lift = fun _ j => flagBandLift (B.test i).path j
  contours : ∀ sign j, ((tests.test ()).geometry.room sign j).good = ((B.test i).geometry.room sign j).good ∧
    ((tests.test ()).geometry.room sign j).side = ((B.test i).geometry.room sign j).side
  determination : ∀ sign j,
    HEq ((tests.test ()).geometry.determination sign j) ((B.test i).geometry.determination sign j)

variable {P : ChartFramePacket A word E V} {Q : PacketRequest m n k b}
  {B : ControlledPacketTests F b W ι} {i : ι}

def RetainedChartResponse.response (S : RetainedChartResponse P Q B i) :
    PacketResponse S.tests (fun _ => S.seed) :=
  P.data.planned_response Q Unit S.tests S.covers S.admission (fun _ => S.seed.flag)

theorem RetainedChartResponse.growth (S : RetainedChartResponse P Q B i)
    (L : PacketRequest m n k b) (demand : L.Refines Q) :
    PacketLabelGrowth S.response.family S.response.evaluation L
      (P.data.uniform_forward_anchors.growthBound L) :=
  plannedResponse_growth_of_refines P.data Q S.tests S.covers S.admission
    (fun _ => S.seed.flag) L demand

/-- The input request supplies a response beyond the selected column without
changing the ordinary function, free path, sides or good contours.
Source: `03-separation.tex:91–147` and `04-calculus.tex:46–77,95–109,751–817`. -/
theorem chartFramePacket_exists_retained_response
    (P : ChartFramePacket A word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (Q : PacketRequest m n k b) (B : ControlledPacketTests F b W ι) (i : ι)
    (X : ChartPathContext E (B.test i).path (B.test i).ordinary.value) (wide : X.width = 4)
    (det : ∀ sign j, (B.test i).geometry.determination sign j =
      chartDetermination E (B.test i).path (B.test i).ordinary.value X.region X.region_open X.analytic)
    (chart : ChartTestRooms E (B.test i))
    (logs : ∀ sign j z, z ∈ ((B.test i).geometry.room sign j).domain → ChartLogRegion (B.test i).path j z)
    (height : ∀ sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      |z.im| ≤ 2 / (B.test i).path.rate j z.re)
    (side : (P.data.plan Q).working.minimumSideWeight ≤ (B.test i).geometry.sideWeight)
    (angles : ∀ j, (B.test i).geometry.epsilon j ≤ (P.data.plan Q).working.maximumJoinEpsilon j)
    (order : (P.data.plan Q).working.jetOrder + (P.data.plan Q).working.taylorOrder ≤
      (B.test i).geometry.jetOrder) (floor : ℝ) :
    Nonempty (RetainedChartResponse P Q B i) := by
  have within (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((B.test i).geometry.room sign j).domain) :
      |z.im| < X.width / (B.test i).path.rate j z.re := by
    rw [wide]
    exact (height sign j z hz).trans_lt
      (div_lt_div_of_pos_right (by norm_num) ((B.test i).geometry.rates_positive sign j z.re hz.1))
  obtain ⟨U, _, _, threshold, _, path, _, input, rooms, _, contours, determinations, range, logRegion⟩ :=
    X.exists_retainedChartTest B i det chart logs within (P.data.plan Q).working side angles order floor
  have chartU (u : Unit) : ChartTestRooms E (U.test u) := by
    cases u
    exact rooms
  obtain ⟨H, comparison, raw⟩ := P.family_coverage Q U chartU
  have ready : ∀ᶠ u in atTop, H.Ready (U.test ()).path u := by
    apply RateThreshold.eventually_ready
    intro e he
    rcases comparison e he with ⟨j, log⟩ | ⟨j, l, order, gap⟩
    · obtain ⟨r, hr, repr⟩ := U.logarithm_comparisons j
      rw [log.trans repr.symm]
      exact U.comparisons_diverge () r hr
    · obtain ⟨r, hr, repr⟩ := U.gap_comparisons j l order
      rw [gap.trans repr.symm]
      exact U.comparisons_diverge () r hr
  obtain ⟨Ev, _, _, _, _, lift, _⟩ := chartFramePacket_evaluation_eventually P (U.test ())
    (U.free_rules ()) rooms range logRegion H (raw ()) ready
  exact ⟨{
    tests := U
    seed := Ev
    covers := by rw [P.comparisons Q]; simp [ControlledPacketTests.Covers]
    admission := (admission Q Unit U).mpr chartU
    threshold := threshold
    path := path
    input := input
    lift := by rwa [path] at lift
    contours := contours
    determination := determinations }⟩

#print axioms chartFramePacket_exists_selected_context
#print axioms chartFramePacket_exists_retained_response
#print axioms RetainedChartResponse.growth

end Hilbert16.FramePolynomial.ChartRoomAssembly
