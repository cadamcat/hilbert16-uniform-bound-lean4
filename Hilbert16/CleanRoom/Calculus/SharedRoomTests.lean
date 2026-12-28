import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SharedAngularRooms
import Hilbert16.FlagPaths.FamilyCapControl
/-! # Controlled tests on shared angular rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Retain the paths, ordinary functions and numerical comparisons when
restricting to smaller angular rooms. The new side weight pays the
request. The own-band scale and backgrounds agree pointwise on the
restricted rooms, and the original ordinary and Taylor controls are kept.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77. -/
theorem ControlledPacketTests.onSubgeometry_at_same_input_values
    (A : ControlledPacketTests F b R ι) (G : ∀ i, AngularGeometry (A.test i).path)
    (later : ∀ i, (A.test i).geometry.commonStart ≤ (G i).commonStart)
    (domains : ∀ i sign j, ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain)
    (scale : ∀ i sign j z, z ∈ ((G i).room sign j).domain →
      ((G i).determination sign j).scale j z = ((A.test i).geometry.determination sign j).scale j z)
    (background : ∀ i sign j z, z ∈ ((G i).room sign j).domain →
      ((G i).determination sign j).background z = ((A.test i).geometry.determination sign j).background z)
    (side : ∀ i, R.minimumSideWeight ≤ (G i).sideWeight)
    (epsilon : ∀ i, (G i).epsilon = (A.test i).geometry.epsilon)
    (order : ∀ i, (G i).jetOrder = (A.test i).geometry.jetOrder)
    (error : VanishingModulus)
    (errors : ∀ i u, (G i).commonStart ≤ u → (G i).error.value u ≤ error.value u)
    (powers : ∀ i, (G i).polylogPower = (A.test i).geometry.polylogPower)
    (K : ℝ) (constant : ∀ i, (G i).constant ≤ max A.commonBound K)
    (N : ℕ) (buffers : ∀ i, (G i).bufferPower ≤ N) :
    ∃ B : ControlledPacketTests F b R ι,
      (∀ i, (B.test i).path = (A.test i).path ∧ (B.test i).ordinary = (A.test i).ordinary ∧
        HEq (B.test i).geometry (G i) ∧ (B.test i).workingAnchor = (G i).commonStart + R.backstep) ∧
      B.threshold = A.threshold ∧ B.backgroundControl = A.backgroundControl ∧
      (∀ M, OrdinaryTaylorControl A M → Nonempty (OrdinaryTaylorControl B M)) := by
  let tests (i : ι) : PacketTest F n b R :=
    { A.test i with
      workingAnchor := (G i).commonStart + R.backstep
      geometry := G i
      working_anchor_after_tuning := by
        have old := (A.test i).working_anchor_after_tuning
        have cut := (A.test i).geometry_backstep
        linarith [later i]
      geometry_order := (order i).symm ▸ (A.test i).geometry_order
      side_weight_guard := side i
      join_epsilon_guard := fun j => congrFun (epsilon i).symm j ▸ (A.test i).join_epsilon_guard j
      full_ordinary_range := fun sign j z hz _ => (A.test i).room_ordinary_range (domains i sign j hz)
      backstep_room := by
        have old := (A.test i).backstep_room
        have cut := (A.test i).geometry_backstep
        linarith [later i]
      path_backstep := by
        have old := (A.test i).path_backstep
        have cut := (A.test i).geometry_backstep
        linarith [later i]
      geometry_backstep := by ring }
  have cut (i : ι) : (A.test i).workingAnchor - R.backstep ≤ (tests i).workingAnchor - R.backstep := by
    rw [← (A.test i).geometry_backstep, ← (tests i).geometry_backstep]
    exact later i
  have inside (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((tests i).geometry.room sign j).domain) :
      z ∈ ((A.test i).geometry.room sign j).domain :=
    domains i sign j hz
  let B : ControlledPacketTests F b R ι :=
    { A with
      test := tests
      ordinary_forward_strip := fun i z hz forward width =>
        A.ordinary_forward_strip i z ((later i).trans_lt hz) ((cut i).trans forward) width
      ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (inside i sign j z hz)
      start_floor := by
        intro i sign j positive
        change (A.test i).path.anchor - A.startFloor ≤ ((G i).room sign j).start
        rw [(G i).common_start]
        exact ((A.start_floor i sign j positive).trans_eq ((A.test i).geometry.common_start sign j)).trans
          (later i)
      polylog_bound := fun i => (powers i).symm ▸ A.polylog_bound i
      bufferBound := N
      buffer_bound := buffers
      cap_control := A.cap_control.reindex id (fun _ => rfl) cut
      commonBound := max A.commonBound K
      commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
      ordinary_jet_bound := fun i j r hr u hu forward =>
        (A.ordinary_jet_bound i j r hr u hu ((cut i).trans forward)).trans (le_max_left _ _)
      positive_jet_small := fun L i j r hr order u hu forward dist =>
        A.positive_jet_small L i j r hr order u hu ((cut i).trans forward) dist
      background_domain := fun i sign j l z hz =>
        A.background_domain i sign j l ⟨inside i sign j z hz.1, (cut i).trans hz.2⟩
      background_value := by
        intro i sign j l z hz
        change (A.backgroundControl i sign j l).value z = ((G i).determination sign j).background z l
        rw [background i sign j z hz]
        exact A.background_value i sign j l (inside i sign j z hz)
      background_bound := fun i sign j l => (A.background_bound i sign j l).trans (le_max_left _ _)
      geometry_bound := constant
      geometry_error := error
      geometry_error_bound := by
        intro i u forward
        exact errors i u ((tests i).geometry_backstep.symm ▸ forward)
      ordinary_room_growth := OrdinaryRoomGrowth.of_sub_rooms_at_same_scale A.ordinary_room_growth tests
        (fun _ => rfl) (fun _ => rfl) inside scale A.threshold
        (fun _ _ h => h) cut
      ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id
        (fun _ => rfl) (fun _ => rfl) (fun i sign j => domains i sign j) le_rfl
      ordinary_room_drift := OrdinaryRoomDrift.of_sub_rooms A.ordinary_room_drift tests id
        (fun _ => rfl) (fun _ => rfl) inside cut }
  refine ⟨B, fun _ => ⟨rfl, rfl, HEq.rfl, rfl⟩, rfl, rfl, fun M T => ⟨?_⟩⟩
  exact {
    constant := T.constant
    constant_positive := T.constant_positive
    smallJets := T.smallJets
    real_jet_bound := fun i j r hr u hu forward => T.real_jet_bound i j r hr u hu ((cut i).trans forward)
    positive_jet_small := fun L i j r hr order u hu forward dist =>
      T.positive_jet_small L i j r hr order u hu ((cut i).trans forward) dist
    comparison := fun i sign j l u v point forward =>
      T.comparison i sign j l u v (inside i sign j _ point) ((cut i).trans forward) }

/-- Retain the paths, ordinary functions and numerical comparisons when
restricting to smaller angular rooms. The new side weight pays the
request, while the retained determinations and join angles stay fixed.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77. -/
theorem ControlledPacketTests.onSubgeometry_with_side_guard
    (A : ControlledPacketTests F b R ι) (G : ∀ i, AngularGeometry (A.test i).path)
    (later : ∀ i, (A.test i).geometry.commonStart ≤ (G i).commonStart)
    (domains : ∀ i sign j, ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain)
    (determination : ∀ i, (G i).determination = (A.test i).geometry.determination)
    (side : ∀ i, R.minimumSideWeight ≤ (G i).sideWeight)
    (epsilon : ∀ i, (G i).epsilon = (A.test i).geometry.epsilon)
    (order : ∀ i, (G i).jetOrder = (A.test i).geometry.jetOrder)
    (error : VanishingModulus)
    (errors : ∀ i u, (G i).commonStart ≤ u → (G i).error.value u ≤ error.value u)
    (powers : ∀ i, (G i).polylogPower = (A.test i).geometry.polylogPower)
    (K : ℝ) (constant : ∀ i, (G i).constant ≤ max A.commonBound K)
    (N : ℕ) (buffers : ∀ i, (G i).bufferPower ≤ N) :
    ∃ B : ControlledPacketTests F b R ι,
      (∀ i, (B.test i).path = (A.test i).path ∧ (B.test i).ordinary = (A.test i).ordinary ∧
        HEq (B.test i).geometry (G i) ∧ (B.test i).workingAnchor = (G i).commonStart + R.backstep) ∧
      B.threshold = A.threshold ∧ B.backgroundControl = A.backgroundControl ∧
      (∀ M, OrdinaryTaylorControl A M → Nonempty (OrdinaryTaylorControl B M)) :=
  ControlledPacketTests.onSubgeometry_at_same_input_values A G later domains
    (fun i sign j z _ => by rw [determination i])
    (fun i sign j z _ => by rw [determination i])
    side epsilon order error errors powers K constant N buffers

/-- Restriction to smaller angular rooms at the original side weight
also preserves the common error of the selected new geometry.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77. -/
theorem ControlledPacketTests.onSubgeometry_with_error
    (A : ControlledPacketTests F b R ι) (G : ∀ i, AngularGeometry (A.test i).path)
    (later : ∀ i, (A.test i).geometry.commonStart ≤ (G i).commonStart)
    (domains : ∀ i sign j, ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain)
    (determination : ∀ i, (G i).determination = (A.test i).geometry.determination)
    (side : ∀ i, (G i).sideWeight = (A.test i).geometry.sideWeight)
    (epsilon : ∀ i, (G i).epsilon = (A.test i).geometry.epsilon)
    (order : ∀ i, (G i).jetOrder = (A.test i).geometry.jetOrder)
    (error : VanishingModulus)
    (errors : ∀ i u, (G i).commonStart ≤ u → (G i).error.value u ≤ error.value u)
    (powers : ∀ i, (G i).polylogPower = (A.test i).geometry.polylogPower)
    (K : ℝ) (constant : ∀ i, (G i).constant ≤ max A.commonBound K)
    (N : ℕ) (buffers : ∀ i, (G i).bufferPower ≤ N) :
    ∃ B : ControlledPacketTests F b R ι,
      (∀ i, (B.test i).path = (A.test i).path ∧ (B.test i).ordinary = (A.test i).ordinary ∧
        HEq (B.test i).geometry (G i) ∧ (B.test i).workingAnchor = (G i).commonStart + R.backstep) ∧
      B.threshold = A.threshold ∧ B.backgroundControl = A.backgroundControl ∧
      (∀ M, OrdinaryTaylorControl A M → Nonempty (OrdinaryTaylorControl B M)) :=
  ControlledPacketTests.onSubgeometry_with_side_guard A G later domains determination
    (fun i => (A.test i).side_weight_guard.trans_eq (side i).symm) epsilon order error errors powers K constant N buffers

/-- A room restriction keeps the original common error when each member
keeps its original error modulus. Source: 03-separation.tex:91–112,132–147. -/
theorem ControlledPacketTests.onSubgeometry
    (A : ControlledPacketTests F b R ι) (G : ∀ i, AngularGeometry (A.test i).path)
    (later : ∀ i, (A.test i).geometry.commonStart ≤ (G i).commonStart)
    (domains : ∀ i sign j, ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain)
    (determination : ∀ i, (G i).determination = (A.test i).geometry.determination)
    (side : ∀ i, (G i).sideWeight = (A.test i).geometry.sideWeight)
    (epsilon : ∀ i, (G i).epsilon = (A.test i).geometry.epsilon)
    (order : ∀ i, (G i).jetOrder = (A.test i).geometry.jetOrder)
    (errors : ∀ i, (G i).error = (A.test i).geometry.error)
    (powers : ∀ i, (G i).polylogPower = (A.test i).geometry.polylogPower)
    (K : ℝ) (constant : ∀ i, (G i).constant ≤ max A.commonBound K)
    (N : ℕ) (buffers : ∀ i, (G i).bufferPower ≤ N) :
    ∃ B : ControlledPacketTests F b R ι,
      (∀ i, (B.test i).path = (A.test i).path ∧ (B.test i).ordinary = (A.test i).ordinary ∧
        HEq (B.test i).geometry (G i) ∧ (B.test i).workingAnchor = (G i).commonStart + R.backstep) ∧
      B.threshold = A.threshold ∧ B.backgroundControl = A.backgroundControl ∧
      (∀ M, OrdinaryTaylorControl A M → Nonempty (OrdinaryTaylorControl B M)) := by
  refine ControlledPacketTests.onSubgeometry_with_error A G later domains determination side epsilon order A.geometry_error
    (fun i u past => ?_) powers K constant N buffers
  rw [errors i]
  exact A.geometry_error_bound i u ((A.test i).geometry_backstep ▸ (later i).trans past)

#print axioms ControlledPacketTests.onSubgeometry_at_same_input_values
#print axioms ControlledPacketTests.onSubgeometry_with_side_guard
#print axioms ControlledPacketTests.onSubgeometry_with_error
#print axioms ControlledPacketTests.onSubgeometry

end Hilbert16.CleanRoom
