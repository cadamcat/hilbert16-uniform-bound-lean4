import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.RequestRooms.AngularRooms
/-! # A family read at a request with a shorter backstep

The rooms of a test start the backstep of its request before its working anchor. The same rooms are those of a test of a
request with a shorter backstep whose working anchor is earlier by the difference, as long as it stays after the anchor of
the path. The family keeps its paths, its ordinary tests, its rooms and every estimate, which read the start of the rooms
only. Source: `02-flags.tex:288–291`; `03-separation.tex:91–112`; `04-calculus.tex:36–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request with another backstep. -/
def rebasedRequest (R : PacketRequest m n k b) {step : ℝ} (positive : 0 < step) : PacketRequest m n k b :=
  { R with backstep := step, backstep_positive := positive }

variable {R : PacketRequest m n k b} {step : ℝ} (positive : 0 < step)

/-- A test with the same rooms at a request with another backstep.
Source: `02-flags.tex:288–291`; `04-calculus.tex:36–53`. -/
def _root_.Hilbert16.Blueprint.PacketTest.rebase (T : PacketTest F n b R) (anchor : T.path.anchor ≤ T.geometry.commonStart + step) :
    PacketTest F n b (rebasedRequest R positive) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.geometry.commonStart + step
  working_anchor_after_tuning := anchor
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz hf := by
    have cut : T.workingAnchor - R.backstep ≤ z.re := by
      rw [← T.geometry_backstep]
      change T.geometry.commonStart + step - step ≤ z.re at hf
      linarith
    exact T.full_ordinary_range sign j z hz cut
  backstep_room := by
    change T.ordinary.start ≤ T.geometry.commonStart + step - step
    rw [add_sub_cancel_right, T.geometry_backstep]
    exact T.backstep_room
  path_backstep := by
    change T.path.start ≤ T.geometry.commonStart + step - step
    rw [add_sub_cancel_right, T.geometry_backstep]
    exact T.path_backstep
  geometry_backstep := by
    change T.geometry.commonStart = T.geometry.commonStart + step - step
    ring

/-- The rooms start where they started. -/
theorem _root_.Hilbert16.Blueprint.PacketTest.rebase_cut (T : PacketTest F n b R) (anchor : T.path.anchor ≤ T.geometry.commonStart + step) :
    (T.rebase positive anchor).workingAnchor - (rebasedRequest R positive).backstep = T.workingAnchor - R.backstep := by
  change T.geometry.commonStart + step - step = _
  rw [add_sub_cancel_right, T.geometry_backstep]

/-- A family with the same rooms at a request with another backstep.
Source: `02-flags.tex:288–291`; `03-separation.tex:91–112`; `04-calculus.tex:36–77`. -/
def _root_.Hilbert16.Blueprint.ControlledPacketTests.rebase {ι : Type} (A : ControlledPacketTests F b R ι)
    (anchor : ∀ i, (A.test i).path.anchor ≤ (A.test i).geometry.commonStart + step) :
    ControlledPacketTests F b (rebasedRequest R positive) ι :=
  have cut : ∀ i, (A.test i).workingAnchor - R.backstep ≤
      ((A.test i).rebase positive (anchor i)).workingAnchor - (rebasedRequest R positive).backstep :=
    fun i => ((A.test i).rebase_cut positive (anchor i)).ge
  { test := fun i => (A.test i).rebase positive (anchor i)
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ => subset_rfl) le_rfl
    ordinary_forward_strip := fun i z hz hf hw => A.ordinary_forward_strip i z hz ((cut i).trans hf) hw
    ordinary_room_width := A.ordinary_room_width
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    startFloor := A.startFloor
    start_floor := A.start_floor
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
    positive_jet_small := fun L i j a ha0 ha u hu hf hw =>
      A.positive_jet_small L i j a ha0 ha u hu ((cut i).trans hf) hw
    backgroundControl := A.backgroundControl
    background_domain := fun i sign j l z hz => A.background_domain i sign j l ⟨hz.1, (cut i).trans hz.2⟩
    background_value := A.background_value
    background_reference := A.background_reference
    background_bound := A.background_bound
    geometry_bound := A.geometry_bound
    geometry_error := A.geometry_error
    geometry_error_bound := fun i u hf => A.geometry_error_bound i u ((cut i).trans hf)
    individual_return := A.individual_return
    ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth
      ⟨K, fun i sign j z hz hf hr => hK i sign j z hz ((cut i).trans hf) hr⟩
    ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift
      ⟨C, fun i sign j z hz hf hv => hC i sign j z hz ((cut i).trans hf) hv⟩ }

variable {ι : Type} (A : ControlledPacketTests F b R ι)
  (anchor : ∀ i, (A.test i).path.anchor ≤ (A.test i).geometry.commonStart + step)

theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.rebase_test (i : ι) :
    (A.rebase positive anchor).test i = (A.test i).rebase positive (anchor i) := rfl

/-- The Taylor control of the ordinary tests is kept. -/
def _root_.Hilbert16.Blueprint.ControlledPacketTests.rebase_taylor {M : ℕ} (H : OrdinaryTaylorControl A M) :
    OrdinaryTaylorControl (A.rebase positive anchor) M where
  constant := H.constant
  constant_positive := H.constant_positive
  smallJets := H.smallJets
  real_jet_bound i j a ha u hu hf :=
    H.real_jet_bound i j a ha u hu (((A.test i).rebase_cut positive (anchor i)).ge.trans hf)
  positive_jet_small L i j a ha0 ha u hu hf hw :=
    H.positive_jet_small L i j a ha0 ha u hu (((A.test i).rebase_cut positive (anchor i)).ge.trans hf) hw
  comparison i sign band j u v hz hf :=
    H.comparison i sign band j u v hz (((A.test i).rebase_cut positive (anchor i)).ge.trans hf)

/-- The angular rooms are kept. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.rebase_angular (angular : A.InAngularRooms) : (A.rebase positive anchor).InAngularRooms :=
  angular

#print axioms ControlledPacketTests.rebase
#print axioms ControlledPacketTests.rebase_taylor
#print axioms ControlledPacketTests.rebase_angular

end Hilbert16.CleanRoom.JointGrowth
