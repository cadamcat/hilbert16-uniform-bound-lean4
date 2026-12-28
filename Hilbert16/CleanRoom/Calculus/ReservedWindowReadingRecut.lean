import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.ReservedWindowAdmissionReply
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Restricting the admitted window and its literal reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {T U : PacketTest F n b W} {s a : ℝ}

/-- Restricting the admission and taking the literal reading commute at
the level of paths, determinations and all three angular regions.
Source: `03-separation.tex:106–112`; `04-calculus.tex:42–77`. -/
theorem PacketTestStartRestriction.on_weaker_request (cut : PacketTestStartRestriction T U s a)
    (fit : R.Refines W) (later : T.workingAnchor ≤ a) :
    PacketTestStartRestriction (T.weaken fit) (U.weaken fit) (a - R.backstep) a := by
  have admissionCut : s = a - W.backstep :=
    cut.start.symm.trans (U.geometry_backstep.trans (congrArg (fun x => x - W.backstep) cut.anchor))
  have earlier : s ≤ a - R.backstep := by
    rw [admissionCut]
    exact sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  have original : T.workingAnchor - R.backstep ≤ a - R.backstep := sub_le_sub_right later _
  have region {X Y : Set ℂ} (restriction : Y = X ∩ {z | s < z.re}) :
      Y ∩ {z | U.workingAnchor - R.backstep < z.re} =
        (X ∩ {z | T.workingAnchor - R.backstep < z.re}) ∩ {z | a - R.backstep < z.re} := by
    rw [restriction, cut.anchor]
    ext z
    constructor
    · rintro ⟨⟨hx, _⟩, late⟩
      exact ⟨⟨hx, original.trans_lt late⟩, late⟩
    · rintro ⟨⟨hx, _⟩, late⟩
      exact ⟨⟨hx, earlier.trans_lt late⟩, late⟩
  refine {
    path := cut.path
    ordinary := congrArg (fun t => t.weaken fit.2.2.2.2.2.2.2.2.1) cut.ordinary
    anchor := cut.anchor
    input := cut.input
    start := congrArg (fun x => x - R.backstep) cut.anchor
    determination := cut.determination
    sideDefining := cut.sideDefining
    sideWeight := cut.sideWeight
    sidePower := cut.sidePower
    epsilon := cut.epsilon
    constant := cut.constant
    error := cut.error
    jetOrder := cut.jetOrder
    polylogPower := cut.polylogPower
    bufferPower := cut.bufferPower
    rooms := cut.rooms
    domains := fun sign j => ?_
    collars := fun sign j => ?_
    fringes := fun sign j => ?_ }
  · simp only [PacketTest.weaken, AngularGeometry.restrictStart_domain]
    exact region (cut.domains sign j)
  · simp only [PacketTest.weaken, AngularGeometry.restrictStart_collar]
    exact region (cut.collars sign j)
  · simp only [PacketTest.weaken, AngularGeometry.restrictStart_fringe]
    exact region (cut.fringes sign j)

#print axioms PacketTestStartRestriction.on_weaker_request

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Move the selected admission to later anchors and evaluate its literal
reading on the same bounded strips. The reading is an exact restriction
of the original literal tests.
Source: `03-separation.tex:106–112`; `04-calculus.tex:42–77,223–241`. -/
theorem WindowTrackedPath.recut_atAdmission (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι}
    (T : WindowTrackedPath V near B O box) (angular : B.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder)) (floor : FloorAfterStarts B)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C (B.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog)
    (anchor : ι → ℝ) (later : ∀ i, (B.test i).workingAnchor ≤ anchor i) :
    ∃ (cut : ControlledPacketStartRestriction B (fun i => anchor i - (P.admission a).backstep) anchor)
      (flag : ∀ i, PacketFlagEvaluation C ((P.reading a cut.family).test i))
      (Y : FlagPacketResponse (P.reading a cut.family) flag)
      (prep : PreparedBeforeData (P.reading a cut.family) (P.reserve a) (P.reserve_nonnegative a)),
      Y.family = P.reading a cut.family ∧ WindowTrackedFamily V near growth Y.family Y.evaluation ∧
      prep.reference = cut.family ∧ prep.RetainsFringe ∧
      ∀ i, (flag i).lift = (seed i).lift ∧
        PacketTestStartRestriction ((P.reading a B).test i) (Y.family.test i)
          (anchor i - (P.working a).backstep) (anchor i) := by
  obtain ⟨cut, flags, cutAngular, cutTaylor, _, same⟩ :=
    contextTests_reanchor_at_order B angular seed taylor anchor later
  have laterCut (i : ι) : (B.test i).workingAnchor - (P.admission a).backstep ≤
      (cut.family.test i).workingAnchor - (P.admission a).backstep := by
    rw [(cut.tests i).anchor]
    exact sub_le_sub_right (later i) _
  have tracked : WindowTrackedPath V near cut.family O box :=
    T.of_later (fun i => (cut.tests i).path) (fun i => (cut.tests i).ordinary.trans (T.ordinary i)) laterCut
  have cutFloor : FloorAfterStarts cut.family := by
    intro i u after
    rw [(cut.tests i).path]
    refine floor i u ?_
    rw [(cut.family.test i).geometry_backstep] at after
    rw [(B.test i).geometry_backstep]
    exact (laterCut i).trans_lt after
  let flag (i : ι) := weakenFlag (flags i) (refines_replyReference (P.working a) (P.reserve_nonnegative a))
  have marked (i : ι) : (flag i).lift = V.mark (cut.family.test i).path.freeLog := by
    change (flags i).lift = _
    rw [(same i).1, (cut.tests i).path]
    exact lifts i
  have newPower (i : ι) : (cut.family.test i).geometry.sidePower = p := (cut.tests i).sidePower.trans (power i)
  obtain ⟨Y, family, reply, _, _⟩ :=
    WindowTrackedPath.reply_atAdmission P a tracked cutAngular cutTaylor low high newPower flag marked
  obtain ⟨prep, reference, fringe⟩ := P.preparedBefore_on_window a cut.family tracked cutAngular cutFloor
  refine ⟨cut, flag, Y, prep, family, reply, reference, fringe, fun i => ⟨(same i).1, ?_⟩⟩
  rw [family]
  exact (cut.tests i).on_weaker_request (refines_replyReference (P.working a) (P.reserve_nonnegative a)) (later i)

#print axioms WindowTrackedPath.recut_atAdmission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
