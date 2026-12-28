import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialShiftedFamilyRooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Fitted family rooms when native indices repeat -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R U W : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 1500000 in
/-- Align every selected native test with its earlier output test. One
native row can have several output rows with different working anchors.
The corresponding tests use their own later cuts within one bounded
delay of the earlier output anchors and keep their original native marks.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–158. -/
theorem prepareLaterNativeFamily_at_bounded_anchors (old : ControlledPacketTests F b U ι)
    (A : ControlledPacketTests F b W ι) (angular : A.InAngularRooms)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) (fit : R.Refines W)
    (order : R.taylorOrder ≤ W.jetOrder) (delay : ℝ)
    (bounded : ∀ i, (A.test i).workingAnchor ≤ (old.test i).workingAnchor + delay)
    (same : ∀ i, SamePacketPath (old.test i) (A.test i))
    (angles : ∀ i j, j ∈ U.retainedJoins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j)
    (contours : ∀ i sign j, j ∈ U.retainedJoins → ∀ u,
      (A.test i).geometry.commonStart < u → (old.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u) :
    ∃ B : ControlledPacketTests F b R ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B R.taylorOrder) ∧ RoomComparisonReadback A B ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (A.test i).workingAnchor ≤ (B.test i).workingAnchor ∧
        (old.test i).workingAnchor ≤ (B.test i).workingAnchor ∧
        (B.test i).workingAnchor ≤ (old.test i).workingAnchor + max delay (max 0 (W.backstep - U.backstep)) ∧
        (old.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart ∧
        (E i).lift = (seed i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      (∀ i sign j, j ∈ U.retainedJoins → ((B.test i).geometry.room sign j).collar ⊆
        ((old.test i).geometry.room sign j).collar) := by
  let a (i : ι) := max (A.test i).workingAnchor
    (max (old.test i).workingAnchor ((old.test i).geometry.commonStart + W.backstep))
  have taylor := ordinaryTaylorAt_of_derivativeTaylor A order fit.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cut, flags, rooms, _, restricted, kept⟩ :=
    contextTests_reanchor_at_order A angular seed taylor a (fun i => le_max_left _ _)
  have starts (i : ι) : (old.test i).geometry.commonStart ≤ (cut.family.test i).geometry.commonStart := by
    rw [(cut.tests i).start]
    exact le_sub_iff_add_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have fromA (i : ι) : (A.test i).geometry.commonStart ≤ (cut.family.test i).geometry.commonStart := by
    rw [(A.test i).geometry_backstep, (cut.tests i).start]
    exact sub_le_sub_right (le_max_left _ _) _
  obtain ⟨B, E, Brooms, jets, readback, retained, collars⟩ :=
    prepareLaterNativeFamily_with_readback old cut.family rooms flags fit order starts
      (fun i => concatenatePath (same i) (kept i).2)
      (fun i j held => (congrFun (cut.tests i).epsilon j).trans (angles i j held))
      (fun i sign j held u past earlier => (congrFun ((cut.tests i).rooms sign j).2.1 u).trans
        (contours i sign j held u ((fromA i).trans_lt past) earlier))
  refine ⟨B, E, Brooms, jets, restricted.trans readback, ?_, collars⟩
  intro i
  obtain ⟨path, atCut, lifts, eps, good⟩ := retained i
  have anchor := atCut.trans (cut.tests i).anchor
  have upper : a i ≤ (old.test i).workingAnchor + max delay (max 0 (W.backstep - U.backstep)) := by
    apply max_le
    · exact (bounded i).trans (add_le_add_right (le_max_left _ _) _)
    · refine max_le (le_add_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))) ?_
      rw [(old.test i).geometry_backstep]
      have paid : W.backstep - U.backstep ≤ max delay (max 0 (W.backstep - U.backstep)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
  have startOfB : (cut.family.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart := by
    rw [(cut.family.test i).geometry_backstep, (B.test i).geometry_backstep, atCut]
    exact sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  exact ⟨concatenatePath (kept i).2 path, (le_max_left _ _).trans_eq anchor.symm,
    ((le_max_left _ _).trans (le_max_right _ _)).trans_eq anchor.symm, anchor.trans_le upper,
    (starts i).trans startOfB, lifts.trans (kept i).1, eps.trans (cut.tests i).epsilon,
    fun sign j => (good sign j).trans ((cut.tests i).rooms sign j).2.1⟩

#print axioms prepareLaterNativeFamily_at_bounded_anchors

end Hilbert16.CleanRoom.JointGrowth
