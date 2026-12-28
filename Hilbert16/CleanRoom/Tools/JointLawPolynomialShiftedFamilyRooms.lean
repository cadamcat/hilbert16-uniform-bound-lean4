import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawRetainedFamilyRooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Fitted polynomial rooms at a common native successor shift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R U W : PacketRequest m n k b} {ι : Type}

/-- Fit the later native rooms on their actual working anchors. One
constant pays all retained collars without changing the contours.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1380–1392;
04-calculus.tex:34–77,95–109. -/
theorem prepareLaterNativeFamily_with_readback (old : ControlledPacketTests F b U ι)
    (A : ControlledPacketTests F b W ι) (angular : A.InAngularRooms)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) (fit : R.Refines W)
    (order : R.taylorOrder ≤ W.jetOrder)
    (starts : ∀ i, (old.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (same : ∀ i, SamePacketPath (old.test i) (A.test i))
    (angles : ∀ i j, j ∈ U.retainedJoins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j)
    (contours : ∀ i sign j, j ∈ U.retainedJoins → ∀ u,
      (A.test i).geometry.commonStart < u → (old.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u) :
    ∃ B : ControlledPacketTests F b R ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B R.taylorOrder) ∧
      RoomComparisonReadback A B ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (E i).lift = (seed i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      (∀ i sign j, j ∈ U.retainedJoins → ((B.test i).geometry.room sign j).collar ⊆
        ((old.test i).geometry.room sign j).collar) := by
  let base := fullRoomWeakenFamily A fit A.commonBound le_rfl
  let flags (i : ι) := weakenFlag (seed i) fit
  have rooms : base.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have jets : Nonempty (OrdinaryTaylorControl base R.taylorOrder) := ordinaryTaylorOnFittedCut A fit order
  let bound := max A.commonBound old.commonBound
  have covers (i : ι) : (base.test i).geometry.constant ≤ bound :=
    (A.geometry_bound i).trans (le_max_left _ _)
  have baseRead : RoomComparisonReadback A base := by
    refine ⟨rfl, ?_, fun _ _ _ _ _ => rfl, fun _ => le_rfl⟩
    intro i sign j z present
    exact (A.test i).weaken_domain_subset fit present
  obtain ⟨B, E, Brooms, kept, roomRead, taylor⟩ :=
    contextTests_raiseRoomConstant_with_readback base rooms flags bound covers
  have Bstarts (i : ι) : (A.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart :=
    ((A.test i).commonStart_le_weakenCut fit).trans_eq (kept i).2.2.1.symm
  have Bpath (i : ι) : SamePacketPath (A.test i) (B.test i) :=
    concatenatePath ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (kept i).1
  have Bconstant (i : ι) : (old.test i).geometry.constant ≤ (B.test i).geometry.constant :=
    ((old.geometry_bound i).trans (le_max_right _ _)).trans_eq (kept i).2.2.2.1.symm
  have Bangles (i : ι) : (B.test i).geometry.epsilon = (A.test i).geometry.epsilon := (kept i).2.2.2.2.2.1
  have Bgood (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good := (kept i).2.2.2.2.2.2 sign j
  obtain ⟨T, F₀, Trooms, readback, retained, collars, Ttaylor⟩ :=
    prepareRetainedFamilyRooms_with_readback old.test B Brooms E (fun i => concatenatePath (same i) (Bpath i))
      (fun i => (starts i).trans (Bstarts i)) Bconstant
      (fun i j held => (congrFun (Bangles i) j).trans (angles i j held))
      (fun i sign j held u past => (congrFun (Bgood i sign j) u).trans
        (contours i sign j held u ((Bstarts i).trans_lt past) (((starts i).trans (Bstarts i)).trans_lt past)))
  refine ⟨T, F₀, Trooms, (jets.elim (taylor _)).elim (Ttaylor _), baseRead.trans (roomRead.trans readback), ?_, collars⟩
  intro i
  obtain ⟨path, anchor, _, lift, epsilon, good⟩ := retained i
  exact ⟨concatenatePath (Bpath i) path, anchor.trans (kept i).2.1,
    lift.trans (kept i).2.2.2.2.1, epsilon.trans (Bangles i), fun sign j => (good sign j).trans (Bgood i sign j)⟩

#print axioms prepareLaterNativeFamily_with_readback
end Hilbert16.CleanRoom.JointGrowth
