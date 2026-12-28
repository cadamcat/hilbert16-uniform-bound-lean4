import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.OrdinaryImage
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # A controlled family with other ordinary tests

The free paths, the angular rooms and the background controls of a controlled family do not depend on
the ordinary coordinates. Together with a family of strip tests of other ordinary coordinates they
form a controlled family there.
Source: `04-calculus.tex:46–77,747–786,1089–1137`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l} {ι : Type}

/-- The numbers of a request, with another ordinary point and another ordinary room. -/
def PacketRequest.relocate (W : PacketRequest m l k c) (room : OrdinaryRoom n b) : PacketRequest m n k b where
  labels := W.labels
  retainedJoins := W.retainedJoins
  domainUses := W.domainUses
  minimumSideWeight := W.minimumSideWeight
  minimumSideWeight_positive := W.minimumSideWeight_positive
  maximumJoinEpsilon := W.maximumJoinEpsilon
  maximumJoinEpsilon_positive := W.maximumJoinEpsilon_positive
  derivatives := {[]}
  derivatives_sublist := by
    intro v hv w sub
    rw [Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.sublist_nil.mp sub
  transitions := W.transitions
  normalizations := W.normalizations
  jetOrder := W.jetOrder
  taylorOrder := W.taylorOrder
  backstep := W.backstep
  backstep_positive := W.backstep_positive
  angularBufferPowers := W.angularBufferPowers
  safeIntervalLength := W.safeIntervalLength
  safeIntervalLength_positive := W.safeIntervalLength_positive
  collarWindowConstant := W.collarWindowConstant
  collarWindowConstant_positive := W.collarWindowConstant_positive
  ordinary := room

variable {W : PacketRequest m l k c} {room : OrdinaryRoom n b}

/-- The member with the same path and rooms and another ordinary test. -/
def swapOrdinary (T : PacketTest F n b (PacketRequest.relocate W room)) (O : OrdinaryTest l c W.jetOrder)
    (range : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → z ∈ O.domain ∧ O.value z ∈ W.ordinary.larger)
    (start : O.start ≤ T.workingAnchor - W.backstep) : PacketTest F l c W where
  path := T.path
  ordinary := O
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz _ => range sign j z hz
  backstep_room := start
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/-- A controlled family keeps its paths, rooms and controls over a family of strip tests of other
ordinary coordinates, once its rooms lie in the inner half of their strip.
Source: `04-calculus.tex:46–77,747–786`. -/
theorem exists_swapStrip (B : ControlledPacketTests F b (PacketRequest.relocate W room) ι) (X : StripTests l c ι)
    (thin : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain → |z.im| < X.width / 2)
    (range : ∀ i z, z ∈ interpolationStrip X.width → X.value i z ∈ W.ordinary.larger)
    (start : ∀ i, X.start i ≤ (B.test i).workingAnchor - W.backstep)
    (slow : X.SlowAbout (fun i => (B.test i).path.anchor) (fun i => (B.test i).workingAnchor - W.backstep)) :
    ∃ A : ControlledPacketTests F c W ι, A.threshold = rateGapThreshold B ∧
      (∀ i, ∃ range start, A.test i = swapOrdinary (B.test i) (X.test W.jetOrder i) range start) ∧
      Nonempty (OrdinaryTaylorControl A W.taylorOrder) := by
  have rangeAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((B.test i).geometry.room sign j).domain) :
      z ∈ (X.test W.jetOrder i).domain ∧ (X.test W.jetOrder i).value z ∈ W.ordinary.larger := by
    have inside := X.half_subset (thin i sign j z hz)
    rw [X.test_domain, X.test_value]
    exact ⟨inside, range i z inside⟩
  have startAt (i : ι) : (X.test W.jetOrder i).start ≤ (B.test i).workingAnchor - W.backstep := by
    rw [X.test_start]; exact start i
  obtain ⟨A, tests, threshold, taylor⟩ := exists_stripFamily (R := W) X
    (fun i => swapOrdinary (B.test i) (X.test W.jetOrder i) (rangeAt i) (startAt i)) (fun _ => rfl) slow thin
    (rateGapThreshold B) (fun _ h => (rateGapThreshold_shape B h).1) (fun _ h => rateGapThreshold_complete B h)
    B.anchor_floor B.free_rules B.cap_control B.commonBound_positive B.geometry_error
    (fun i => ⟨B.geometry_bound i, B.polylog_bound i, B.buffer_bound i, B.geometry_error_bound i⟩)
    B.backgroundControl (fun i sign j r => ⟨B.background_bound i sign j r, B.background_reference i sign j r,
      fun z hz => ⟨B.background_domain i sign j r ⟨hz, (B.test i).cut_le_re_of_mem_room hz⟩,
        B.background_value i sign j r hz⟩⟩)
  exact ⟨A, threshold, fun i => ⟨rangeAt i, startAt i, congrFun tests i⟩, taylor⟩

#print axioms exists_swapStrip

end Hilbert16.CleanRoom
