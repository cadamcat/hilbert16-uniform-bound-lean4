import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.RequestRooms.AngularRooms
/-! # A later physical cut of an angular family

The free paths, determinations, ordinary functions and Taylor data
are retained on the later forward regions.
Source: 03-separation.tex:91–112,1236–1297;
04-calculus.tex:40–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.CleanRoom

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {ι : Type}

/-- Move each working cut to the right, with the original free path
and global ordinary test. -/
def ControlledPacketTests.reanchor (A : ControlledPacketTests F b W ι)
    (anchor : ι → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ anchor i) :
    ControlledPacketTests F b W ι :=
  have cut (i : ι) : (A.test i).workingAnchor - W.backstep ≤ anchor i - W.backstep :=
    sub_le_sub_right (later i) _
  have sub (i : ι) (sign : Bool) (j : Fin m) :
      (((A.test i).reanchor (anchor i) (later i)).geometry.room sign j).domain ⊆
        ((A.test i).geometry.room sign j).domain :=
    fun _ hz => (A.test i).reanchor_domain_subset (anchor i) (later i) hz
  { test := fun i => (A.test i).reanchor (anchor i) (later i)
    ordinary_forward_strip := fun i z h hz width =>
      A.ordinary_forward_strip i z (by
        rw [(A.test i).geometry_backstep]
        exact (cut i).trans_lt h) ((cut i).trans hz) width
    ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (sub i sign j hz)
    startFloor := A.startFloor
    start_floor := fun i sign j hj => by
      have bound := A.start_floor i sign j hj
      rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at bound
      exact bound.trans (cut i)
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := A.free_rules
    cap_control := A.cap_control.reindex id (fun _ => rfl) cut
    commonBound := A.commonBound
    commonBound_positive := A.commonBound_positive
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := A.comparisons_diverge
    ordinary_jet_bound := fun i j a ha u hu hf => A.ordinary_jet_bound i j a ha u hu ((cut i).trans hf)
    positive_jet_small := fun L i j a ha order u hu hf close =>
      A.positive_jet_small L i j a ha order u hu ((cut i).trans hf) close
    backgroundControl := A.backgroundControl
    background_domain := fun i sign j l z hz =>
      A.background_domain i sign j l ⟨sub i sign j hz.1, (cut i).trans hz.2⟩
    background_value := fun i sign j l => (A.background_value i sign j l).mono (sub i sign j)
    background_reference := A.background_reference
    background_bound := A.background_bound
    geometry_bound := A.geometry_bound
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hf => A.geometry_error_bound i u ((cut i).trans hf)
    individual_return := A.individual_return
    ordinary_room_growth := let ⟨M, estimate⟩ := A.ordinary_room_growth
      ⟨M, fun i sign j z hz hf hr => estimate i sign j z (sub i sign j hz) ((cut i).trans hf) hr⟩
    ordinary_room_drift := let ⟨M, estimate⟩ := A.ordinary_room_drift
      ⟨M, fun i sign j z hz hf hv => estimate i sign j z (sub i sign j hz) ((cut i).trans hf) hv⟩
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id (fun _ => rfl)
      (fun _ => rfl) sub le_rfl }

variable {A : ControlledPacketTests F b W ι} {anchor : ι → ℝ}
  {later : ∀ i, (A.test i).workingAnchor ≤ anchor i}

theorem PacketTest.InAngularRoomsAt.reanchor {T : PacketTest F n b W} {p : AngularParameters m} {a : ℝ}
    (rooms : T.InAngularRoomsAt p) (late : T.workingAnchor ≤ a) : (T.reanchor a late).InAngularRoomsAt p := by
  refine ⟨rooms.1, rooms.2.1, ?_, rooms.2.2.2.1, ?_⟩
  · intro sign j u past
    have old : (T.geometry.room sign j).start < u := by
      rw [T.geometry.common_start]
      exact (T.commonStart_le_cut late).trans_lt past
    exact rooms.2.2.1 sign j u old
  · intro sign j hj u past
    have old : (T.geometry.room sign j).start < u := by
      rw [T.geometry.common_start]
      exact (T.commonStart_le_cut late).trans_lt past
    exact rooms.2.2.2.2 sign j hj u old

/-- The restarted family keeps each numerical control, including the
modulus on windows about the unchanged tuning anchors. -/
theorem ControlledPacketTests.WithinWindowControls.reanchor {K : FamilyControls m}
    (controls : A.WithinWindowControls K) (anchor : ι → ℝ)
    (later : ∀ i, (A.test i).workingAnchor ≤ anchor i) :
    (A.reanchor anchor later).WithinWindowControls K := by
  have cut (i : ι) : (A.test i).workingAnchor - W.backstep ≤ anchor i - W.backstep :=
    sub_le_sub_right (later i) _
  have sub (i : ι) (sign : Bool) (j : Fin m) :
      (((A.test i).reanchor (anchor i) (later i)).geometry.room sign j).domain ⊆
        ((A.test i).geometry.room sign j).domain :=
    fun _ hz => (A.test i).reanchor_domain_subset (anchor i) (later i) hz
  refine ⟨?_, fun i => (controls.explicit i).mono (cut i), ?_, controls.buffers, ?_⟩
  · refine ⟨controls.hard.common, controls.hard.polylog, controls.hard.buffer, controls.hard.start,
      controls.hard.anchor, controls.hard.side, fun i => (controls.hard.rooms i).reanchor (later i),
      controls.hard.rates, controls.hard.error, controls.hard.smallJets, ?_, ?_, ?_⟩
    · intro d e c next order child free ε ε0 i u late after
      exact controls.hard.cap d e c next order child free ε ε0 i u late ((cut i).trans after)
    · intro i sign j z hz after height
      exact controls.hard.drift i sign j z (sub i sign j hz) ((cut i).trans after) height
    · exact ⟨controls.hard.taylor.1, fun i sign j l u v hz =>
        controls.hard.taylor.2 i sign j l u v (sub i sign j hz)⟩
  · intro i u after
    apply controls.floor i u
    rw [(A.test i).geometry_backstep]
    exact (cut i).trans_lt after
  · obtain ⟨T, size, small⟩ := controls.jets
    let T' : OrdinaryTaylorControl (A.reanchor anchor later) W.taylorOrder :=
      { constant := T.constant
        constant_positive := T.constant_positive
        smallJets := T.smallJets
        real_jet_bound := fun i j a ha u hu hf => T.real_jet_bound i j a ha u hu ((cut i).trans hf)
        positive_jet_small := fun L i j a ha hM u hu hf hL =>
          T.positive_jet_small L i j a ha hM u hu ((cut i).trans hf) hL
        comparison := fun i sign j l u v hv hf =>
          T.comparison i sign j l u v (sub i sign j hv) ((cut i).trans hf) }
    exact ⟨T', size, small⟩

#print axioms ControlledPacketTests.reanchor
#print axioms ControlledPacketTests.WithinWindowControls.reanchor

end Hilbert16.Blueprint
