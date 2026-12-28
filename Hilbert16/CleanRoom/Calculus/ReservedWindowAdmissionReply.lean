import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The literal reply of an admitted bounded window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- An admitted bounded window gives a prepared reference of its own
literal reading, including the fringe at every held join.
Source: `04-calculus.tex:42–77,948–1004`. -/
theorem PreparedScalarAnswers.preparedBefore_on_window (P : PreparedScalarAnswers V.carrier C growth)
    (a : P.Answer) (B : ControlledPacketTests F b (P.admission a) ι) {strip : StripTests n b ι}
    (T : WindowTrackedPath V near B strip box) (angular : B.InAngularRooms) (floor : FloorAfterStarts B) :
    ∃ prep : PreparedBeforeData (P.reading a B) (P.reserve a) (P.reserve_nonnegative a),
      prep.reference = B ∧ prep.RetainsFringe := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  exact ⟨PreparedBeforeData.ofRestriction (P.reserve_nonnegative a) B fit rfl angular T.rulesTo floor, rfl,
    PreparedBeforeData.ofRestriction_retainsFringe B fit angular T.rulesTo floor⟩

/-- The earlier admission pays the selected scalar reply, while the
tracked strip is read at the literal working cut.
Source: `04-calculus.tex:42–77,95–127,223–241`. -/
theorem WindowTrackedPath.reply_withAdmission (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {strip : StripTests n b ι}
    (tracked : WindowTrackedPath V near (P.reading a B) strip box) (angular : B.InAngularRooms)
    (carried : V.carrier.Carries B)
    {power : ℝ} (low : 2 < power) (high : power ≤ V.power)
    (powers : ∀ i, (B.test i).geometry.sidePower = power)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧
      WindowTrackedFamily V near growth Y.family Y.evaluation ∧
      PlannedCuts ((P.cuts a).plan ⟨(P.working a).refines_refl, fun _ h => h, le_rfl, le_rfl⟩) Y ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far ∧ ResponseSourceLosses Y := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let A := P.reading a B
  have readAngular : A.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have readTaylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder) :=
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) carried.taylor
  obtain ⟨Y, family, cuts, labels, far, common, targets, losses⟩ := P.reply a ι B angular carried seed
  have own (i : ι) : (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog := by
    have same : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
    have mark : (seed i).lift = V.mark (A.test i).path.freeLog := lifts i
    rw [same, mark, (Y.same_inputs i).1]
  have strips : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)),
      (∀ i, (A.test i).path.domain = univ) ∧ FrameReferences V.chart A ∧
        IsCompact box ∧ box ⊆ near ∧ (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) ∧
        (∀ i, (A.test i).ordinary = O.test (P.working a).jetOrder i) ∧
        (∀ i, O.start i ≤ (A.test i).workingAnchor - (P.working a).backstep) ∧
        O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - (P.working a).backstep) :=
    ⟨strip, box, tracked.whole, tracked.references, tracked.compact, tracked.inside, tracked.range,
      tracked.ordinary, tracked.started, tracked.slow⟩
  exact ⟨Y, family, ⟨family.symm ▸ strips, family.symm ▸ tracked.explicit,
    family.symm ▸ readAngular, family.symm ▸ readTaylor, own,
    ⟨power, low, high, fun i => (Y.side_power i).trans (powers i)⟩, labels⟩, cuts, far, common, targets, losses⟩

/-- The selected scalar is evaluated on the literal restriction of its
admitted strip. Its truncations, growth, marks and estimates are those of
that answer, and carriage is checked down to the earlier cut.
Source: `04-calculus.tex:42–77,95–127,223–241`. -/
theorem WindowTrackedPath.reply_atAdmission (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {strip : StripTests n b ι}
    (T : WindowTrackedPath V near B strip box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {power : ℝ} (low : 2 < power) (high : power ≤ V.power)
    (powers : ∀ i, (B.test i).geometry.sidePower = power)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧
      WindowTrackedFamily V near growth Y.family Y.evaluation ∧
      PlannedCuts ((P.cuts a).plan ⟨(P.working a).refines_refl, fun _ h => h, le_rfl, le_rfl⟩) Y ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far ∧ ResponseSourceLosses Y := by
  have tracked : WindowTrackedPath V near (P.reading a B) strip box :=
    T.of_later (fun _ => rfl) T.ordinary
      (fun i => sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) (B.test i).workingAnchor)
  have carried : V.carrier.Carries B := V.carrier_carries.mpr
    ⟨T.rulesTo, fun i => (powers i).trans_le high, T.references, taylor⟩
  exact WindowTrackedPath.reply_withAdmission P a tracked angular carried low high powers seed lifts

#print axioms PreparedScalarAnswers.preparedBefore_on_window
#print axioms WindowTrackedPath.reply_withAdmission
#print axioms WindowTrackedPath.reply_atAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
