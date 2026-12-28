import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.AuxiliaryChartResponseFamily
import Hilbert16.ChartRoomContinuation.CoveredFrameGrowthTransfer
import Hilbert16.ChartRoomContinuation.FrameSampleFamily
import Hilbert16.ChartRoomContinuation.FrameSampleRooms
import Hilbert16.ChartRoomContinuation.ResponseOwnerTransfer
import Hilbert16.ChartRoomContinuation.RetainedChartResponse
import Hilbert16.ChartRoomContinuation.SamplePreservingRootTailFamily
import Hilbert16.ChartRoomContinuation.SamplePreservingSelectedRooms
import Hilbert16.FlagContours.Buffered
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-! # Selected frame samples with their exact growth estimates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates Hilbert16.FlagContours

private theorem coverage_on_member
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {B : ControlledPacketTests F b W ι} {Ev : ∀ i, PacketEvaluation C (B.test i)}
    (cover : PacketFamilyCoverage B Ev) (i : ι) :
    PacketFamilyCoverage (B.reindex (fun _ : Unit => i)) (fun _ => Ev i) := by
  obtain ⟨H, shapes, cover⟩ := cover
  exact ⟨H, shapes, fun _ z h => cover i z h⟩

/-- The selected chart samples keep their atoms and exact request-level
growth on their own independent inputs.
Source: `03-separation.tex:91–147` and `04-calculus.tex:46–77,95–109,223–241,288–304,795–817`. -/
theorem frameSamplesWithCoverageAt_of_responses
    {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) : FrameSamplesWithCoverageAt P := by
  intro admission copies R Q ready ι T old frame cover rooms taylor atoms order μ
  obtain ⟨K, H, available, family⟩ := frameSampleRoomsAtWithInputControls_of_admissible_bands P
    admission copies R Q ready ι T old frame cover rooms taylor atoms order μ
  refine ⟨K, H, available, ?_⟩
  intro points past small late tested incident nonreal angular inside
  obtain ⟨B, out, range, logarithm, controls⟩ := family points past small late tested incident nonreal angular inside
  obtain ⟨V₀, _, _, coverage, lifts⟩ :=
    chartFrame_sampleFamily_with_band_lifts P copies old out range logarithm angular incident
  choose X width det using fun i => chartFramePacket_exists_selected_context P B i (out.interpolated i).some
  have response (i : ι) : Nonempty (RetainedChartResponse P Q B i) :=
    chartFramePacket_exists_retained_response P admission Q B i (X i) (width i) (det i)
      (out.rooms.1 i) (logarithm i) (controls i).2.2.2
      (by rw [(controls i).1]; exact (T.test i).side_weight_guard)
      (fun j => by rw [(controls i).2.1]; exact (T.test i).join_epsilon_guard j)
      (controls i).2.2.1 (points i).re
  let responses (i : ι) := (response i).some
  obtain ⟨tail⟩ := exists_samplePreservingBranchTails responses (fun i => (points i).re) out.rooms.1 coverage
  have selected := out.on_root_tails tail
  have range' (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((tail.family.test i).geometry.room sign j).domain) :
      (tail.family.test i).ordinary.value z ∈ E.domain := by
    rw [tail.ordinary i]
    exact range i sign j z (tail.subroom i sign j hz)
  have logarithm' (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((tail.family.test i).geometry.room sign j).domain) :
      ChartLogRegion (tail.family.test i).path j z := by
    rw [tail.path i]
    exact logarithm i sign j z (tail.subroom i sign j hz)
  obtain ⟨Ev, sample, background, covered, retainedLifts⟩ :=
    chartFrame_sampleFamily_with_band_lifts P copies old selected range' logarithm' angular incident
  refine ⟨tail.family, Ev, selected, sample, background, coverage_on_member covered, ?_⟩
  intro i L demand
  let θ := posMin (B.test i).geometry.epsilon / 4
  have angle := posMin_spec (B.test i).geometry.epsilon_positive
  have positive : 0 < θ := div_pos angle.1 (by norm_num)
  have half : θ ≤ 1 / 2 := by dsimp [θ]; linarith only [angle.2.1]
  have smallAngle (j : Fin m) : θ ≤ (B.test i).geometry.epsilon j / 4 :=
    div_le_div_of_nonneg_right (angle.2.2 j) (by norm_num)
  obtain ⟨U⟩ := chartFramePacket_exists_auxiliaryChartResponseFamily P admission Q B i (X i)
    (det i) (points i).re θ positive half
  have growth := labelGrowth_on_samplePreservingBranchTail responses U tail (X i) (det i)
    half smallAngle (out.half i) (lifts i) L ready.2.2.2.1 demand
  have liftEq : (Ev i).lift = (tail.evaluation i).lift := by
    rw [retainedLifts i, tail.lift i, lifts i, tail.path i]
  exact labelGrowth_of_covered_matching_lifts (P.data.plan R)
    (tail.family.reindex (fun _ : Unit => i)) (fun _ => Ev i) (fun _ => tail.evaluation i)
    (fun _ => liftEq) L demand.growthDemand (coverage_on_member covered i) (coverage_on_member tail.coverage i) growth

theorem frameSamplesWithCoverage : FrameSamplesWithCoverage :=
  fun P => frameSamplesWithCoverageAt_of_responses P

#print axioms SelectedRooms.on_root_tails
#print axioms frameSamplesWithCoverageAt_of_responses
#print axioms frameSamplesWithCoverage

end Hilbert16.FramePolynomial.ChartRoomAssembly
