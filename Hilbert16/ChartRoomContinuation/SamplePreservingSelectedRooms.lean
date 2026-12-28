import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.FrameSampleRooms
import Hilbert16.ChartRoomContinuation.SamplePreservingRootTailFamily
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # The selected sample rooms on the restricted root tails -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {Core : PacketCore Tag F n b} {D : PacketData Core} {ι : Type}

private theorem chartDetermination_heq_of_path_eq
    {p q : FreePath F} (h : p = q) {f : ℂ → ComplexSpace n} {U : Set ℂ}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ f U) :
    HEq (chartDetermination E p f U openU analytic) (chartDetermination E q f U openU analytic) := by
  subst q
  rfl

private theorem interpolatedMember_of_same_data
    {R R' : PacketRequest m n k b} {t : PacketTest F n b R} {u : PacketTest F n b R'}
    (I : InterpolatedMember E t) (path : u.path = t.path) (value : u.ordinary.value = t.ordinary.value)
    (det : ∀ sign j, HEq (u.geometry.determination sign j) (t.geometry.determination sign j)) :
    Nonempty (InterpolatedMember E u) := by
  refine ⟨{
    request := I.request
    scheme := I.scheme
    sample := I.sample
    bump := I.bump
    bump_positive := I.bump_positive
    bump_le := I.bump_le
    formula := I.formula
    strip_width := I.strip_width
    entire := by rw [path]; exact I.entire
    value := value.trans I.value
    reference := ?_
    range := I.range
    compact := I.compact
    chart := I.chart
    maps := I.maps
    determination := ?_ }⟩
  · intro x hx l
    rw [path] at hx ⊢
    exact I.reference x hx l
  · intro sign j
    exact eq_of_heq ((det sign j).trans ((heq_of_eq (I.determination sign j)).trans
      (chartDetermination_heq_of_path_eq path.symm I.formula.test.domain_open I.formula.test.holomorphic)))

/-- The selected rooms keep their ordinary data and all sample incidences
when the root rooms are restricted beyond the samples. Source:
`03-separation.tex:91–118,141–147` and `04-calculus.tex:46–77,795–817`. -/
theorem SelectedRooms.on_root_tails {R Q : PacketRequest m n k b}
    {A : ControlledPacketTests F b (D.plan Q).working ι}
    {B : ControlledPacketTests F b (D.plan R).working ι}
    {Ev : ∀ i, PacketEvaluation Core (B.test i)} {target : ι → Bool → Set ℂ}
    {points : ι → ℂ} {K : ComplexPathLiftControl}
    (H : SelectedRooms E A B points K)
    (tail : SamplePreservingRootTailFamilyAt E B Ev target (fun i => (points i).re)) :
    SelectedRooms E A tail.family points K := by
  refine {
    covers := ?_
    rooms := ?_
    angles := fun i j hj => by rw [tail.epsilon i]; exact H.angles i j hj
    half := fun i j => by rw [tail.epsilon i]; exact H.half i j
    bands := fun i sign j hz => tail.bands i sign j _ le_rfl (H.bands i sign j hz)
    interpolated := ?_
    freeLog := fun i => by rw [tail.path i]; exact H.freeLog i
    jets := fun i => by unfold TestsJetEquivalent; rw [tail.path i, tail.ordinary i]; exact H.jets i
    input := fun i => by unfold PacketTest.input; rw [tail.path i, tail.ordinary i]; exact H.input i
    anchor := fun i => by rw [tail.anchor i]; exact H.anchor i
    ready := fun i => by rw [tail.threshold, tail.path i]; exact H.ready i
    common_bound := by rw [tail.bounds.1]; exact H.common_bound
    small_jets := by rw [tail.bounds.2.1]; exact H.small_jets
    geometry_error := by rw [tail.bounds.2.2.1]; exact H.geometry_error
    polylog_bound := fun i => by rw [tail.polylogPower i]; exact H.polylog_bound i
    buffer_bound := fun i => by rw [tail.bufferPower i]; exact H.buffer_bound i
    zero := fun i j hz => by rw [tail.ordinary i]; exact H.zero i j hz
    affine := fun i p M hM => by rw [tail.ordinary i]; exact H.affine i p M hM }
  · rw [ControlledPacketTests.Covers, tail.threshold]
    exact H.covers
  · obtain ⟨side, eps, fixed⟩ := H.rooms.2
    exact ⟨tail.chart, side, eps, fun i => by
      rw [tail.sideWeight i, tail.epsilon i]
      exact fixed i⟩
  · intro i
    exact interpolatedMember_of_same_data (H.interpolated i).some (tail.path i)
      (congrArg OrdinaryTest.value (tail.ordinary i)) (tail.determination i)

#print axioms SelectedRooms.on_root_tails

end Hilbert16.FramePolynomial.ChartRoomAssembly
