import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledThinFamily
import Hilbert16.CleanRoom.Calculus.ScheduledThinReadback
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawThinnerRooms
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.RequestRooms.AngularRooms
/-! # Thinning a family at its prescribed column

The reference is narrowed before its working anchor is moved. Its
earlier cut and the literal selection move by exactly the same amount.
At the latter cut the first band has the prescribed depth, and every
retained determination is read back on the original tests.
Source: `03-separation.tex:91–147,191–205,276–277`,
`04-calculus.tex:34–77,95–127,223–241,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {R : PacketRequest m n k b} {ι : Type} {credit : ℝ} {H : RateThreshold m}

set_option maxHeartbeats 3200000 in
theorem thinAtColumn (A : ControlledPacketTests F b R ι) (positive : 0 ≤ credit)
    (admitted : FamilyAdmittedAt carrier A credit) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (s : ι → ℝ) (after : ∀ i, (A.test i).workingAnchor - R.backstep ≤ s i)
    (numerical : CommonFar A H)
    (past : ∀ i u, (A.test i).workingAnchor - R.backstep < u → H.Ready (A.test i).path u → s i < u)
    (δ : ι → ℝ → ℝ) (continuous : ∀ i, Continuous (δ i)) (pos : ∀ i u, 0 < δ i u) :
    ∃ B : ControlledPacketTests F b (R.familyAdmission credit positive) ι,
      B.InAngularRooms ∧ carrier.Carries B ∧
      let Y := B.weaken (R.refines_familyAdmission positive) rfl
      ∃ flags : ∀ i, PacketFlagEvaluation C (Y.test i), FlagSourceStartAdvance seed flags H ∧
        (∀ i, (Y.test i).ordinary = (A.test i).ordinary) ∧ (∀ i, (Y.test i).path = (A.test i).path) ∧
        (∀ i, (Y.test i).geometry.commonStart = s i) ∧
        (∀ i, (Y.test i).workingAnchor = s i + R.backstep) ∧
        (∀ i, 9 ≤ (Y.test i).geometry.bufferPower) ∧
        ∀ i sign (j : Fin m), j.val = 0 → ∀ u, s i < u → -δ i u ≤ ((Y.test i).geometry.room sign j).lower u := by
  obtain ⟨_, ⟨reference⟩⟩ := admitted.2.2
  let W := R.familyAdmission credit positive
  let fit := R.refines_familyAdmission positive
  have paths (i : ι) : (reference.reference.test i).path = (A.test i).path :=
    (congrArg PacketTest.path (reference.reads i)).symm
  let X : ControlledPacketTests F b W ι := withReadingThreshold reference.reference A paths
  have same (i) : A.test i = (X.test i).weaken fit := reference.reads i
  have carried : carrier.Carries X :=
    ⟨reference.admitted.2.tuned, reference.admitted.2.side_power, reference.admitted.2.references,
      reference.admitted.2.taylor⟩
  obtain ⟨T⟩ := ThinAdmission.exists_on X δ continuous pos
  let a i := s i + R.backstep
  have later (i) : (T.family.test i).workingAnchor ≤ a i := by
    have old := after i
    rw [same i] at old
    rw [T.tests i]
    exact sub_le_iff_le_add.mp old
  have start (i) : (T.family.test i).geometry.commonStart ≤ a i - W.backstep := by
    rw [(T.family.test i).geometry_backstep]
    exact sub_le_sub_right (later i) _
  obtain ⟨B⟩ := controlledPacket_startRestriction_exists T.family _ a start later (fun _ => rfl)
  have thinned := T.carried carried
  obtain ⟨rooms, taylor⟩ := B.angularTaylor (T.angular reference.admitted.1) thinned.taylor later
  have held : carrier.Carries B.family := by
    refine thinned.on_paths id ?_ (fun i => (start i).trans_eq (B.tests i).start.symm)
      (fun i => (B.tests i).sidePower.trans_le (thinned.side_power i)) taylor
    intro i
    unfold SamePacketPath
    rw [(B.tests i).path, (B.tests i).ordinary]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨flags, advance, ordinary, path⟩ := T.readback fit rfl same rfl B later numerical
    (fun i u cut ready => by simpa [a] using past i u cut ready) seed
  refine ⟨B.family, rooms, held, flags, advance, ordinary, path, ?_, ?_, ?_, ?_⟩
  · intro i
    change (B.family.test i).workingAnchor - R.backstep = _
    rw [(B.tests i).anchor]
    exact add_sub_cancel_right _ _
  · exact fun i => (B.tests i).anchor
  · intro i
    exact (T.buffer i).trans_eq (B.tests i).bufferPower.symm
  · intro i sign j zero u late
    change -δ i u ≤ ((B.family.test i).geometry.room sign j).lower u
    rw [((B.tests i).rooms sign j).1]
    refine T.first pos i sign j zero u ((start i).trans_lt ?_)
    change s i + R.backstep - (R.backstep + credit) < u
    linarith

#print axioms thinAtColumn

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
