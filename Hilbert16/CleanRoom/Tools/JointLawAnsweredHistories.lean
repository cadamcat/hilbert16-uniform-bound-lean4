import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawContinuedStateOnReply
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSourceRoomReadback
import Hilbert16.CleanRoom.Tools.JointLawWeakenedHistorySupply
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RequestRooms.AngularRooms
/-! # Histories on the answered requests of a scalar

A history of the new scalar is a finite state at one of its answered requests together with a history of the
context on the same path, at the same determinations, angles and good contours. The context pays the numerical
controls of the answer, and keeps its own finite demands and its own ordinary room. A later finite request first
chooses the later answer. The context then continues its own history at the raised controls, and the estimates of
the answer are read on the continued path.
Source: `03-separation.tex:91–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OwningSymbols (roomInter)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {Ctx : PacketData C} {growth : PacketRequest m n k b → ℝ}

/-- A state of the new scalar at an answered request, on a history of the context which pays the controls of the
answer and has the same retained joins. Source: `03-separation.tex:91–112,142–147,191–205,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/
structure AnsweredHistory (V : PacketPathSupply C Ctx) (P : ScalarAnswers Ctx.carrier Out growth) where
  answer : P.Answer
  family : ControlledPacketTests F b (P.working answer) Unit
  evaluation : ∀ i, PacketEvaluation Out (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  native : V.History
  fit : ControlFit (P.working answer) (V.state native).request
  joins : (V.state native).request.retainedJoins = (P.working answer).retainedJoins
  origin : PolynomialStateOnContext ⟨P.working answer, family, evaluation, bounds⟩
    ((V.state native).family.test ()) ((V.state native).evaluation ()).lift
  measured : ∀ R, R.Refines (P.working answer) → PacketLabelGrowth family evaluation R (growth R)

variable {V : PacketPathSupply C Ctx} {P : ScalarAnswers Ctx.carrier Out growth}

/-- The free path and the ordinary input agree along a chain of tests. -/
theorem samePath_trans {U W R : PacketRequest m n k b} {T : PacketTest F n b U} {S : PacketTest F n b W}
    {A : PacketTest F n b R} (first : SamePacketPath T S) (second : SamePacketPath S A) : SamePacketPath T A :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1, first.2.2.1.trans second.2.2.1,
    first.2.2.2.1.trans second.2.2.2.1, first.2.2.2.2.1.trans second.2.2.2.2.1,
    first.2.2.2.2.2.trans second.2.2.2.2.2⟩

/-- The finite state of a history. -/
def AnsweredHistory.state (h : AnsweredHistory V P) : PacketPathState Out :=
  ⟨P.working h.answer, h.family, h.evaluation, h.bounds⟩

/-- The later answer fixes the later request of the context, and its estimates are read on the continued path.
Source: `03-separation.tex:91–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241,407–429`. -/
theorem AnsweredHistory.continues (same : SameFrame C Out) (carried : CarriedHistories Ctx V)
    (h : AnsweredHistory V P) (R : PacketRequest m n k b) (later : LaterRequestExtension h.state.request R) :
    ∃ reached : AnsweredHistory V P, PathContinuationBase h.state R reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ reached.state.request.collarWindowConstant := by
  obtain ⟨a, paid, extension, joins, _⟩ := P.later h.answer R later
  let W := P.working a
  let N := (V.state h.native).request
  let O := roomInter N.ordinary W.ordinary
  let demand := controlDemand N W O W.maximumJoinEpsilon W.maximumJoinEpsilon_positive
  have nativeLater : LaterRequestExtension N demand :=
    controlDemand_later h.fit h.joins W extension O Set.inter_subset_left Set.inter_subset_left _ _
      (fun j held => (h.fit.angle j).trans (extension.2.1 j held))
  have words : HeldDemandsKept N demand :=
    controlDemand_held N W O _ _
  let next := V.next h.native demand nativeLater words
  have requested : demand.Refines (V.state next).request := V.requested h.native _ nativeLater words
  have fit : ControlFit W (V.state next).request :=
    (controlDemand_fit N W O _ _).trans (ControlFit.of_refines requested)
  have nextJoins : (V.state next).request.retainedJoins = W.retainedJoins :=
    V.extension_joins h.native _ nativeLater words
  let N' := V.state next
  have range : PacketFamilyOrdinaryRange N'.family W.ordinary := PacketFamilyOrdinaryRange.of_box_subset _ _
    (requested.2.2.2.2.2.2.2.2.2.2.2.2.1.trans Set.inter_subset_right)
  let read₀ := testsAtControls W N'.family range
  let A : ControlledPacketTests F b W Unit := fullRoomWeakenFamily read₀ fit.refines read₀.commonBound le_rfl
  let flags (i : Unit) : PacketFlagEvaluation Out (A.test i) :=
    same.flag (weakenFlag (flagAtControls W (range i) (N'.evaluation i).flag) fit.refines)
  have order : W.taylorOrder ≤ N'.request.jetOrder :=
    (controlDemand_paysTaylor N W O _ _).trans requested.2.2.2.2.2.2.2.2.1
  obtain ⟨taylorA⟩ : Nonempty (OrdinaryTaylorControl A W.taylorOrder) := ordinaryTaylorOnFittedCut read₀ fit.refines order
  obtain ⟨B, E, inside, read, cutRooms, taylorB, _⟩ := contextTests_cutAngularRooms_at_member_parameters A flags
  have angularB : B.InAngularRooms :=
    ⟨⟨(A.test ()).geometry.sideWeight, (A.test ()).geometry.epsilon⟩, (A.test ()).side_weight_guard,
      fun i => by cases i; exact inside ()⟩
  let old := h.family.test ()
  let M := max (B.test ()).geometry.constant old.geometry.constant
  obtain ⟨T, G, angular, raised, readT, taylorT⟩ := contextTests_raiseRoomConstant_with_readback B angularB E M
    (fun i => by cases i; exact le_max_left _ _)
  obtain ⟨pathB, anchorB, startB, liftB, epsilonB, goodB⟩ := read ()
  obtain ⟨pathT, anchorT, startT, constantT, liftT, epsilonT, goodT⟩ := raised ()
  let late : ℝ := max (T.test ()).workingAnchor (max old.workingAnchor (old.geometry.commonStart + W.backstep))
  obtain ⟨S, seeds, angularS, ⟨taylorS⟩, readS, kept⟩ := contextTests_reanchor_at_order T angular G
    ((taylorB _ taylorA).elim (taylorT _)) (fun _ => late)
    (fun i => by cases i; exact le_max_left _ _)
  have cut := S.tests ()
  obtain ⟨liftS, pathS⟩ := kept ()
  let U := S.family.test ()
  let Nt := N'.family.test ()
  -- the prepared test on the continued path of the context
  have pathN : SamePacketPath Nt U :=
    samePath_trans (samePath_trans (samePath_trans (show SamePacketPath Nt (A.test ()) from
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) pathB) pathT) pathS
  have anchorN : Nt.workingAnchor ≤ U.workingAnchor := by
    have : Nt.workingAnchor = (T.test ()).workingAnchor := (anchorT.trans anchorB).symm
    rw [this, cut.anchor]
    exact le_max_left _ _
  have startA : Nt.geometry.commonStart ≤ (A.test ()).geometry.commonStart :=
    (testAtControls W Nt (range ())).commonStart_le_weakenCut fit.refines
  have startTU : (T.test ()).geometry.commonStart ≤ U.geometry.commonStart := by
    rw [(T.test ()).geometry_backstep, cut.start]
    exact sub_le_sub_right (le_max_left _ _) _
  have startN : Nt.geometry.commonStart ≤ U.geometry.commonStart :=
    startA.trans ((startT.trans startB).symm.le.trans startTU)
  have anglesN (j : Fin m) : U.geometry.epsilon j = Nt.geometry.epsilon j :=
    (congrFun cut.epsilon j).trans ((congrFun epsilonT j).trans (congrFun epsilonB j))
  have goodN (sign : Bool) (j : Fin m) (u : ℝ) :
      (U.geometry.room sign j).good u = (Nt.geometry.room sign j).good u :=
    (congrFun (cut.rooms sign j).2.1 u).trans ((congrFun (goodT sign j) u).trans (congrFun (goodB sign j) u))
  have liftN : (seeds ()).lift = (N'.evaluation ()).lift :=
    liftS.trans (liftT.trans liftB)
  -- the prepared test on the path of the old state
  let No := (V.state h.native).family.test ()
  have pathO : SamePacketPath old U := by
    have back : SamePacketPath old No := by
      obtain ⟨a, b, c, d, e, f⟩ := h.origin.path
      exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm⟩
    exact samePath_trans (samePath_trans back (V.same_path h.native _ nativeLater words)) pathN
  have anchorO : old.workingAnchor ≤ U.workingAnchor := by
    rw [cut.anchor]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have startO : old.geometry.commonStart ≤ U.geometry.commonStart := by
    rw [cut.start]
    exact (le_sub_iff_add_le).mpr ((le_max_right _ _).trans (le_max_right _ _))
  have constantO : old.geometry.constant ≤ U.geometry.constant := by
    rw [cut.constant, constantT]
    exact le_max_right _ _
  have markO : (seeds ()).lift = (h.state.evaluation ()).lift :=
    liftN.trans ((V.lifts h.native _ nativeLater words).trans h.origin.lifts.symm)
  have heldN {j : Fin m} (held : j ∈ (P.working h.answer).retainedJoins) :
      j ∈ (V.state h.native).request.retainedJoins := h.joins ▸ held
  have anglesO : ∀ j ∈ (P.working h.answer).retainedJoins, U.geometry.epsilon j = old.geometry.epsilon j :=
    fun j held => (anglesN j).trans (((V.joins h.native _ nativeLater words false j (heldN held)).1).trans
      (h.origin.angles j).symm)
  have goodO : ∀ sign j, j ∈ (P.working h.answer).retainedJoins → ∀ u, U.geometry.commonStart < u →
      (U.geometry.room sign j).good u = (old.geometry.room sign j).good u := by
    intro sign j held u past
    have afterOld : old.geometry.commonStart < u := startO.trans_lt past
    refine (goodN sign j u).trans (((V.joins h.native _ nativeLater words sign j (heldN held)).2 u ?_ ?_).trans
      (h.origin.good sign j u afterOld).symm)
    · exact (Nt.geometry.common_start sign j).trans_lt (startN.trans_lt past)
    · exact (No.geometry.common_start sign j).trans_lt (h.origin.start.trans_lt afterOld)
  obtain ⟨Z, given, rooms, continued, time, keptLift, epsilon, keptGood, keptCollars, taylorZ, powerZ⟩ :=
    Hilbert16.CleanRoom.prepareRetainedSourceRooms_with_power old S.family angularS (seeds ()) pathO startO constantO anglesO goodO
  let seed : ∀ i, PacketFlagEvaluation Out (Z.test i) := fun i => by cases i; exact given
  -- the chart of the context carries the prepared test
  have startZ : Nt.geometry.commonStart ≤ (Z.test ()).geometry.commonStart := by
    refine startN.trans_eq ?_
    rw [U.geometry_backstep, (Z.test ()).geometry_backstep, time]
  have powerN : (Z.test ()).geometry.sidePower ≤ Nt.geometry.sidePower :=
    powerZ.trans_le ((readS.side_power ()).trans ((readT.side_power ()).trans (cutRooms.sidePower ()).le))
  have held : Ctx.carrier.Carries Z := carried.carries (fun _ => next) (fun _ => samePath_trans pathN continued)
    (fun _ => startZ) (fun _ => powerN) (taylorZ _ taylorS)
  obtain ⟨O, family, _, grows, _⟩ := P.reply a Unit Z rooms held seed
  obtain ⟨base, collar, keeps, state, grown⟩ :=
    packetContinuedStateOnSelectedReply ((P.cuts a).plan paid) joins h.state extension S.family Z (seeds ()) O
      (O.keepsJoins_of_family_eq family)
      pathO anchorO markO anglesO goodO continued time keptLift epsilon keptGood keptCollars grows
  let reached : AnsweredHistory V P := {
    answer := a
    family := O.family
    evaluation := O.evaluation
    bounds := O.bounds
    native := next
    fit := fit
    joins := nextJoins
    origin := state.of_context_readback pathN anchorN startN liftN anglesN (fun sign j u _ => goodN sign j u)
    measured := grown }
  exact ⟨reached, base, keeps, collar⟩

#print axioms AnsweredHistory.continues

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OwningSymbols (roomInter)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {Ctx : PacketData C} {growth : PacketRequest m n k b → ℝ}

/-- A state of the new scalar at an answered request, on a history of the context which pays the controls of the
answer and has the same retained joins. Source: `03-separation.tex:91–112,142–147,191–205,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/
structure PreparedAnsweredHistory (V : PacketPathSupply C Ctx) (P : PreparedScalarAnswers Ctx.carrier Out growth) where
  answer : P.Answer
  family : ControlledPacketTests F b (P.working answer) Unit
  evaluation : ∀ i, PacketEvaluation Out (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  native : V.History
  fit : ControlFit (P.working answer) (V.state native).request
  joins : (V.state native).request.retainedJoins = (P.working answer).retainedJoins
  origin : PolynomialStateOnContext ⟨P.working answer, family, evaluation, bounds⟩
    ((V.state native).family.test ()) ((V.state native).evaluation ()).lift
  measured : ∀ R, R.Refines (P.working answer) → PacketLabelGrowth family evaluation R (growth R)

variable {V : PacketPathSupply C Ctx} {P : PreparedScalarAnswers Ctx.carrier Out growth}

/-- The finite state of a history. -/
def PreparedAnsweredHistory.state (h : PreparedAnsweredHistory V P) : PacketPathState Out :=
  ⟨P.working h.answer, h.family, h.evaluation, h.bounds⟩

/-- The later answer fixes the later request of the context. Its estimates are read on the continued path,
with side power bounded by that of the native state.
Source: `03-separation.tex:91–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241,407–429`. -/
theorem PreparedAnsweredHistory.continues_with_sidePower (same : SameFrame C Out)
    (carried : CarriedHistories Ctx V)
    (h : PreparedAnsweredHistory V P) (R : PacketRequest m n k b) (later : LaterRequestExtension h.state.request R) :
    ∃ reached : PreparedAnsweredHistory V P, PathContinuationBase h.state R reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ reached.state.request.collarWindowConstant ∧
      (reached.state.family.test ()).geometry.sidePower ≤
        ((V.state reached.native).family.test ()).geometry.sidePower := by
  obtain ⟨a, paid, extension, joins, _⟩ := P.later h.answer R later
  let W := P.admission a
  let readFit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  have extendsAdmission : LaterRequestExtension h.state.request W :=
    ⟨extension.1.trans readFit, extension.2⟩
  let N := (V.state h.native).request
  let O := roomInter N.ordinary W.ordinary
  let demand := controlDemand N W O W.maximumJoinEpsilon W.maximumJoinEpsilon_positive
  have nativeLater : LaterRequestExtension N demand :=
    controlDemand_later h.fit h.joins W extendsAdmission O Set.inter_subset_left Set.inter_subset_left _ _
      (fun j held => (h.fit.angle j).trans (extension.2.1 j held))
  have words : HeldDemandsKept N demand :=
    controlDemand_held N W O _ _
  let next := V.next h.native demand nativeLater words
  have requested : demand.Refines (V.state next).request := V.requested h.native _ nativeLater words
  have fit : ControlFit W (V.state next).request :=
    (controlDemand_fit N W O _ _).trans (ControlFit.of_refines requested)
  have nextJoins : (V.state next).request.retainedJoins = W.retainedJoins :=
    V.extension_joins h.native _ nativeLater words
  let N' := V.state next
  have range : PacketFamilyOrdinaryRange N'.family W.ordinary := PacketFamilyOrdinaryRange.of_box_subset _ _
    (requested.2.2.2.2.2.2.2.2.2.2.2.2.1.trans Set.inter_subset_right)
  let read₀ := testsAtControls W N'.family range
  let A : ControlledPacketTests F b W Unit := fullRoomWeakenFamily read₀ fit.refines read₀.commonBound le_rfl
  let flags (i : Unit) : PacketFlagEvaluation Out (A.test i) :=
    same.flag (weakenFlag (flagAtControls W (range i) (N'.evaluation i).flag) fit.refines)
  have order : W.taylorOrder ≤ N'.request.jetOrder :=
    (controlDemand_paysTaylor N W O _ _).trans requested.2.2.2.2.2.2.2.2.1
  obtain ⟨taylorA⟩ : Nonempty (OrdinaryTaylorControl A W.taylorOrder) := ordinaryTaylorOnFittedCut read₀ fit.refines order
  obtain ⟨B, E, inside, read, cutRooms, taylorB, _⟩ := contextTests_cutAngularRooms_at_member_parameters A flags
  have angularB : B.InAngularRooms :=
    ⟨⟨(A.test ()).geometry.sideWeight, (A.test ()).geometry.epsilon⟩, (A.test ()).side_weight_guard,
      fun i => by cases i; exact inside ()⟩
  let old := h.family.test ()
  let M := max (B.test ()).geometry.constant old.geometry.constant
  obtain ⟨T, G, angular, raised, readT, taylorT⟩ := contextTests_raiseRoomConstant_with_readback B angularB E M
    (fun i => by cases i; exact le_max_left _ _)
  obtain ⟨pathB, anchorB, startB, liftB, epsilonB, goodB⟩ := read ()
  obtain ⟨pathT, anchorT, startT, constantT, liftT, epsilonT, goodT⟩ := raised ()
  let late : ℝ := max (T.test ()).workingAnchor (max old.workingAnchor (old.geometry.commonStart + W.backstep))
  obtain ⟨S, seeds, angularS, ⟨taylorS⟩, readS, kept⟩ := contextTests_reanchor_at_order T angular G
    ((taylorB _ taylorA).elim (taylorT _)) (fun _ => late)
    (fun i => by cases i; exact le_max_left _ _)
  have cut := S.tests ()
  obtain ⟨liftS, pathS⟩ := kept ()
  let U := S.family.test ()
  let Nt := N'.family.test ()
  -- the prepared test on the continued path of the context
  have pathN : SamePacketPath Nt U :=
    samePath_trans (samePath_trans (samePath_trans (show SamePacketPath Nt (A.test ()) from
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) pathB) pathT) pathS
  have anchorN : Nt.workingAnchor ≤ U.workingAnchor := by
    have : Nt.workingAnchor = (T.test ()).workingAnchor := (anchorT.trans anchorB).symm
    rw [this, cut.anchor]
    exact le_max_left _ _
  have startA : Nt.geometry.commonStart ≤ (A.test ()).geometry.commonStart :=
    (testAtControls W Nt (range ())).commonStart_le_weakenCut fit.refines
  have startTU : (T.test ()).geometry.commonStart ≤ U.geometry.commonStart := by
    rw [(T.test ()).geometry_backstep, cut.start]
    exact sub_le_sub_right (le_max_left _ _) _
  have startN : Nt.geometry.commonStart ≤ U.geometry.commonStart :=
    startA.trans ((startT.trans startB).symm.le.trans startTU)
  have anglesN (j : Fin m) : U.geometry.epsilon j = Nt.geometry.epsilon j :=
    (congrFun cut.epsilon j).trans ((congrFun epsilonT j).trans (congrFun epsilonB j))
  have goodN (sign : Bool) (j : Fin m) (u : ℝ) :
      (U.geometry.room sign j).good u = (Nt.geometry.room sign j).good u :=
    (congrFun (cut.rooms sign j).2.1 u).trans ((congrFun (goodT sign j) u).trans (congrFun (goodB sign j) u))
  have liftN : (seeds ()).lift = (N'.evaluation ()).lift :=
    liftS.trans (liftT.trans liftB)
  -- the prepared test on the path of the old state
  let No := (V.state h.native).family.test ()
  have pathO : SamePacketPath old U := by
    have back : SamePacketPath old No := by
      obtain ⟨a, b, c, d, e, f⟩ := h.origin.path
      exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm⟩
    exact samePath_trans (samePath_trans back (V.same_path h.native _ nativeLater words)) pathN
  have anchorO : old.workingAnchor ≤ U.workingAnchor := by
    rw [cut.anchor]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have startO : old.geometry.commonStart ≤ U.geometry.commonStart := by
    rw [cut.start]
    exact (le_sub_iff_add_le).mpr ((le_max_right _ _).trans (le_max_right _ _))
  have constantO : old.geometry.constant ≤ U.geometry.constant := by
    rw [cut.constant, constantT]
    exact le_max_right _ _
  have markO : (seeds ()).lift = (h.state.evaluation ()).lift :=
    liftN.trans ((V.lifts h.native _ nativeLater words).trans h.origin.lifts.symm)
  have heldN {j : Fin m} (held : j ∈ (P.working h.answer).retainedJoins) :
      j ∈ (V.state h.native).request.retainedJoins := h.joins ▸ held
  have anglesO : ∀ j ∈ (P.working h.answer).retainedJoins, U.geometry.epsilon j = old.geometry.epsilon j :=
    fun j held => (anglesN j).trans (((V.joins h.native _ nativeLater words false j (heldN held)).1).trans
      (h.origin.angles j).symm)
  have goodO : ∀ sign j, j ∈ (P.working h.answer).retainedJoins → ∀ u, U.geometry.commonStart < u →
      (U.geometry.room sign j).good u = (old.geometry.room sign j).good u := by
    intro sign j held u past
    have afterOld : old.geometry.commonStart < u := startO.trans_lt past
    refine (goodN sign j u).trans (((V.joins h.native _ nativeLater words sign j (heldN held)).2 u ?_ ?_).trans
      (h.origin.good sign j u afterOld).symm)
    · exact (Nt.geometry.common_start sign j).trans_lt (startN.trans_lt past)
    · exact (No.geometry.common_start sign j).trans_lt (h.origin.start.trans_lt afterOld)
  obtain ⟨Z, given, rooms, continued, time, keptLift, epsilon, keptGood, keptCollars, taylorZ, powerZ⟩ :=
    Hilbert16.CleanRoom.prepareRetainedSourceRooms_with_power old S.family angularS (seeds ()) pathO startO constantO anglesO goodO
  let seed : ∀ i, PacketFlagEvaluation Out (Z.test i) := fun i => by cases i; exact given
  -- the chart of the context carries the prepared test
  have startZ : Nt.geometry.commonStart ≤ (Z.test ()).geometry.commonStart := by
    refine startN.trans_eq ?_
    rw [U.geometry_backstep, (Z.test ()).geometry_backstep, time]
  have powerN : (Z.test ()).geometry.sidePower ≤ Nt.geometry.sidePower :=
    powerZ.trans_le ((readS.side_power ()).trans ((readT.side_power ()).trans (cutRooms.sidePower ()).le))
  have held : Ctx.carrier.Carries Z := carried.carries (fun _ => next) (fun _ => samePath_trans pathN continued)
    (fun _ => startZ) (fun _ => powerN) (taylorZ _ taylorS)
  let Aread := S.family.weaken readFit rfl
  let Zread := P.reading a Z
  let seedRead (i : Unit) : PacketFlagEvaluation Out (Zread.test i) := weakenFlag (seed i) readFit
  let oldSeedRead := weakenFlag (seeds ()) readFit
  obtain ⟨O, family, _, grows, _⟩ := P.reply a Unit Z rooms held seedRead
  have startRead : U.geometry.commonStart ≤ (Aread.test ()).geometry.commonStart :=
    U.commonStart_le_weakenCut readFit
  have goodRead (sign : Bool) (j : Fin m) (held : j ∈ (P.working h.answer).retainedJoins)
      (u : ℝ) (past : (Aread.test ()).geometry.commonStart < u) :
      ((Aread.test ()).geometry.room sign j).good u = (old.geometry.room sign j).good u :=
    goodO sign j held u (startRead.trans_lt past)
  have collarsRead (sign : Bool) (j : Fin m) (held : j ∈ h.state.request.retainedJoins) :
      ((Zread.test ()).geometry.room sign j).collar ⊆ (old.geometry.room sign j).collar := by
    intro z hz
    exact keptCollars sign j held ⟨(Z.test ()).weaken_domain_subset readFit hz.1, hz.2⟩
  obtain ⟨base, collar, keeps, state, grown⟩ :=
    packetContinuedStateOnSelectedReply ((P.cuts a).plan paid) joins h.state extension Aread Zread oldSeedRead O
      (O.keepsJoins_of_family_eq family)
      pathO anchorO markO anglesO goodRead continued time keptLift epsilon keptGood collarsRead grows
  let reached : PreparedAnsweredHistory V P := {
    answer := a
    family := O.family
    evaluation := O.evaluation
    bounds := O.bounds
    native := next
    fit := (ControlFit.of_refines readFit).trans fit
    joins := nextJoins
    origin := state.of_context_readback pathN anchorN (startN.trans startRead) liftN anglesN (fun sign j u _ => goodN sign j u)
    measured := grown }
  refine ⟨reached, base, keeps, collar, ?_⟩
  change (O.family.test ()).geometry.sidePower ≤ Nt.geometry.sidePower
  rw [family]
  exact powerN

/-- Continue an answered history along the same path and retain its joined contours. -/
theorem PreparedAnsweredHistory.continues (same : SameFrame C Out) (carried : CarriedHistories Ctx V)
    (h : PreparedAnsweredHistory V P) (R : PacketRequest m n k b) (later : LaterRequestExtension h.state.request R) :
    ∃ reached : PreparedAnsweredHistory V P, PathContinuationBase h.state R reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ reached.state.request.collarWindowConstant := by
  obtain ⟨reached, base, collars, window, _⟩ := h.continues_with_sidePower same carried R later
  exact ⟨reached, base, collars, window⟩

#print axioms PreparedAnsweredHistory.continues_with_sidePower
#print axioms PreparedAnsweredHistory.continues

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
