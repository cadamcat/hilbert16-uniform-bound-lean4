import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Filter
open scoped Topology

/- Choose cut=max(old commonStart,workingAnchor-backstep-2) and retain anchors.
Both alternatives lie strictly before the anchor backstep. Apply the given
restriction and read its exact start/anchor fields. Copy angular controls:
the old start bound dominates both alternatives, paths and anchors agree,
and every remaining geometry bound is retained by the test restriction. -/
/-- Cutting each room at the larger of its old start and the anchor backstep
minus two gives an all-member start floor, with the same anchors and uniform
angular controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem passiveProfile_startFloorRestriction_exists
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (restriction : PacketStartRestrictionStatement C)
    (A : ControlledPacketTests F b R ℕ)
    (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (angular : UniformFamilyControls A) :
    ∃ Q : PacketFamilyStartRestriction A E B
      (fun a => max (A.test a).geometry.commonStart
        ((A.test a).workingAnchor - R.backstep - 2))
      (fun a => (A.test a).workingAnchor),
      (∀ a, (Q.controlled.family.test a).workingAnchor = (A.test a).workingAnchor) ∧
      (∀ a, (Q.controlled.family.test a).geometry.commonStart =
        max (A.test a).geometry.commonStart ((A.test a).workingAnchor - R.backstep - 2)) ∧
      (∀ a, (Q.controlled.family.test a).workingAnchor - R.backstep - 2 ≤
        (Q.controlled.family.test a).geometry.commonStart) ∧
      Nonempty (UniformFamilyControls Q.controlled.family) := by
  obtain ⟨Q⟩ :=
    restriction R ℕ A E B
      (fun a => max (A.test a).geometry.commonStart
        ((A.test a).workingAnchor - R.backstep - 2))
      (fun a => (A.test a).workingAnchor)
      (fun _ => le_max_left _ _)
      (fun _ => le_rfl)
      (fun a => by
        have h := (A.test a).geometry_backstep
        rw [max_eq_left (by linarith)]
        exact h)
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (Q.controlled.tests a).anchor
  · intro a
    exact (Q.controlled.tests a).start
  · intro a
    rw [(Q.controlled.tests a).anchor, (Q.controlled.tests a).start]
    exact le_max_right _ _
  · exact ⟨{
      start := angular.start
      start_bound := fun q => by
        rw [(Q.controlled.tests q).start, (Q.controlled.tests q).path,
          (Q.controlled.tests q).anchor]
        exact max_le (angular.start_bound q)
          (le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _)))
      path_bound := fun q => by
        rw [(Q.controlled.tests q).path, (Q.controlled.tests q).anchor]
        exact angular.path_bound q
      polylogPower := angular.polylogPower
      polylog_bound := fun q => by
        rw [(Q.controlled.tests q).polylogPower]
        exact angular.polylog_bound q
      bufferPower := angular.bufferPower
      buffer_bound := fun q => by
        rw [(Q.controlled.tests q).bufferPower]
        exact angular.buffer_bound q
      sideWeight := angular.sideWeight
      side_weight_bound := fun q => by
        rw [(Q.controlled.tests q).sideWeight]
        exact angular.side_weight_bound q
      epsilon := angular.epsilon
      epsilon_positive := angular.epsilon_positive
      epsilon_fixed := fun q j => by
        rw [(Q.controlled.tests q).epsilon]
        exact angular.epsilon_fixed q j
    }⟩

end Hilbert16.OrdinaryPacketPackages
