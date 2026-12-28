import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LoweredFamily
/-! # Ordinary tests on covered angular rooms
Source: 04-calculus.tex:40–77,745–786.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Use the ordinary test from an earlier reading on angular rooms
covered by that reading. -/
def testWithCoveredOrdinary (T A : PacketTest F n b R)
    (later : A.workingAnchor - R.backstep ≤ T.workingAnchor - R.backstep)
    (inside : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      ∃ sign' j', z ∈ (A.geometry.room sign' j').domain) : PacketTest F n b R :=
  { T with
    ordinary := A.ordinary
    full_ordinary_range := fun sign j z hz _ => by
      obtain ⟨sign', j', old⟩ := inside sign j z hz
      exact A.room_ordinary_range old
    backstep_room := A.backstep_room.trans later }

/-- Transfer the full-forward ordinary controls and small-jet window
controls once the new rooms have been covered. The new path and all its
angular data are those of the selected family. -/
theorem exists_familyWithCoveredOrdinary (A B : ControlledPacketTests F b R ι)
    (later : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - R.backstep)
    (anchor : ∀ i, (B.test i).path.anchor = (A.test i).path.anchor)
    (rates : ∀ i (e : RateExpression m), EqOn (e.eval (B.test i).path) (e.eval (A.test i).path)
      (Ici ((A.test i).workingAnchor - R.backstep)))
    (inside : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      |z.im| ≤ 1 ∧ ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain) :
    ∃ C : ControlledPacketTests F b R ι, C.threshold = A.threshold ∧
      ∀ i, C.test i = testWithCoveredOrdinary (B.test i) (A.test i) (later i)
        (fun sign j z hz => (inside i sign j z hz).2) := by
  let T (i : ι) := testWithCoveredOrdinary (B.test i) (A.test i) (later i)
    (fun sign j z hz => (inside i sign j z hz).2)
  obtain ⟨D, derivative⟩ := ordinary_deriv_bound A
  refine ⟨{ B with
    test := T
    ordinary_forward_strip := fun i z past cut width => by
      apply A.ordinary_forward_strip i z _ ((later i).trans cut) width
      rw [(A.test i).geometry_backstep]
      change (B.test i).geometry.commonStart < z.re at past
      rw [(B.test i).geometry_backstep] at past
      exact (later i).trans_lt past
    ordinary_room_width := fun i sign j z hz => by
      obtain ⟨_, sign', j', old⟩ := inside i sign j z hz
      exact A.ordinary_room_width i sign' j' z old
    commonBound := max A.commonBound B.commonBound
    commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
    smallJets := A.smallJets
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun i e he => by
      apply (A.comparisons_diverge i e he).congr'
      filter_upwards [eventually_ge_atTop ((A.test i).workingAnchor - R.backstep)] with u past
      exact (rates i e.1 past).symm
    ordinary_jet_bound := fun i j a order u domain cut =>
      (A.ordinary_jet_bound i j a order u domain ((later i).trans cut)).trans (le_max_left _ _)
    positive_jet_small := fun L i j a positive order u domain cut near =>
      A.positive_jet_small L i j a positive order u domain ((later i).trans cut)
        (by simpa only [show (T i).path.anchor = (A.test i).path.anchor from anchor i] using near)
    background_bound := fun i sign j l => (B.background_bound i sign j l).trans (le_max_right _ _)
    geometry_bound := fun i => (B.geometry_bound i).trans (le_max_right _ _)
    individual_return := A.individual_return
    ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound T A.threshold B.bufferBound B.buffer_bound D
      (fun i sign j z hz _ _ => by
        obtain ⟨height, sign', j', old⟩ := inside i sign j z hz
        exact derivative i sign' j' z old height)
    ordinary_room_drift := by
      obtain ⟨K, drift⟩ := A.ordinary_room_drift
      refine ⟨K, fun i sign j z hz cut height => ?_⟩
      obtain ⟨_, sign', j', old⟩ := inside i sign j z hz
      exact drift i sign' j' z old ((later i).trans cut) height
    ordinary_derivative_taylor := by
      obtain ⟨K, positive, taylor⟩ := A.ordinary_derivative_taylor
      refine ⟨K, positive, fun i sign band j u v hz => ?_⟩
      obtain ⟨_, sign', j', old⟩ := inside i sign band _ hz
      exact taylor i sign' j' j u v old }, rfl, fun _ => rfl⟩

#print axioms exists_familyWithCoveredOrdinary

end Hilbert16.CleanRoom
