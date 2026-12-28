import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.TrackedReceding
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Histories of tracked tests

A finite state of the scalar of a served chart is one tracked test at an answered request, with the estimates of the
answer. At a later finite request the later answer is chosen first. The service of the chart then continues the test on
its own path, and the answer gives the estimates.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:78–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {R W : PacketRequest m n k b} {ι κ : Type}

/-! ### Requests with the empty word and a longer backstep -/

/-- A request with the empty derivative word and at least the given backstep. The empty word asks for the logarithmic
growth of the scalar alone. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
def withPhase (R : PacketRequest m n k b) (step : ℝ) : PacketRequest m n k b :=
  { R with
    derivatives := insert [] R.derivatives
    derivatives_sublist := by
      intro w hw v sub
      rcases Finset.mem_insert.mp hw with rfl | old
      · rw [List.eq_nil_of_sublist_nil sub]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (R.derivatives_sublist w old v sub)
    backstep := max R.backstep step
    backstep_positive := lt_max_of_lt_left R.backstep_positive }

theorem withPhase_refines (R : PacketRequest m n k b) (step : ℝ) : R.Refines (withPhase R step) :=
  ⟨Subset.rfl, Subset.rfl, Finset.subset_insert _ _, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl,
    le_rfl, le_max_left _ _, Subset.rfl, Subset.rfl, fun _ h => h⟩

theorem withPhase_later {Q : PacketRequest m n k b} (step : ℝ) (later : LaterRequestExtension R Q) :
    LaterRequestExtension R (withPhase Q step) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, rest⟩ := later
  exact ⟨⟨h1, h2, h3.trans (Finset.subset_insert _ _), h4, h5, h6, h7, h8, h9, h10, h11.trans (le_max_left _ _), h12, h13,
    h14⟩, rest⟩

theorem withPhase_fits {Q : PacketRequest m n k b} (step : ℝ) (fit : OrdinaryRoomFits C R Q) :
    OrdinaryRoomFits C R (withPhase Q step) := fit

/-! ### Families with the estimates of an answer -/

/-- A family of tracked tests in the angular rooms of its request, at the marks of the chart, with one side power between
two and that of the chart, and with the growth of every smaller demand.
Source: `02-flags.tex:288–364,581–597`; `03-separation.tex:78–112,142–172`; `04-calculus.tex:34–77,95–127,223–241`. -/
structure TrackedFamily (V : ServedChart C) (near : Set (ComplexSpace n)) (growth : PacketRequest m n k b → ℝ)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) : Prop where
  strips : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)), Tracked V near A O box
  angular : A.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)
  lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog
  power : ∃ p, 2 < p ∧ p ≤ V.power ∧ ∀ i, (A.test i).geometry.sidePower = p
  labels : ∀ L, L.Refines W → PacketLabelGrowth A E L (growth L)

/-- A family of tests over whole paths, each of which is explicit from a later column of its own on, and whose rules
reach down to the cut of its test (`02-flags.tex:286–336`), in the angular rooms of its request, at the marks of the chart
and with the growth of every smaller demand. The later column may depend on the test.
Source: `02-flags.tex:288–364,581–597`; `03-separation.tex:78–112,142–172`; `04-calculus.tex:34–77,95–127,223–241`. -/
structure TrackedMembers (V : ServedChart C) (near : Set (ComplexSpace n)) (growth : PacketRequest m n k b → ℝ)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i)) : Prop where
  strips : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)), TrackedRays V near A O box
  explicit : ∀ i, ∃ late, ExplicitPath (A.test i).path late
  rules : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - W.backstep)
  angular : A.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)
  lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog
  power : ∃ p, 2 < p ∧ p ≤ V.power ∧ ∀ i, (A.test i).geometry.sidePower = p
  labels : ∀ L, L.Refines W → PacketLabelGrowth A E L (growth L)

variable {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

theorem TrackedFamily.members {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (T : TrackedFamily V near growth A E) : TrackedMembers V near growth A E where
  strips := by
    obtain ⟨O, box, tracked⟩ := T.strips
    exact ⟨O, box, tracked.toTrackedRays⟩
  explicit i := by
    obtain ⟨_, _, tracked⟩ := T.strips
    exact ⟨_, tracked.explicit i⟩
  rules i := by
    obtain ⟨_, _, tracked⟩ := T.strips
    exact (tracked.explicit i).rulesTo
  angular := T.angular
  taylor := T.taylor
  lifts := T.lifts
  power := T.power
  labels := T.labels

theorem TrackedMembers.reindex {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (T : TrackedMembers V near growth A E) (index : κ → ι) :
    TrackedMembers V near growth (A.reindex index) (fun a => E (index a)) where
  strips := by
    obtain ⟨O, box, tracked⟩ := T.strips
    exact ⟨O.reindex index, box, tracked.reindex index⟩
  explicit a := T.explicit (index a)
  rules a := T.rules (index a)
  angular := T.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (index a)⟩
  taylor := T.taylor.map fun H => ⟨H.constant, H.constant_positive, H.smallJets, fun a => H.real_jet_bound (index a),
    fun L a => H.positive_jet_small L (index a), fun a => H.comparison (index a)⟩
  lifts a := T.lifts (index a)
  power := by
    obtain ⟨p, low, high, same⟩ := T.power
    exact ⟨p, low, high, fun a => same (index a)⟩
  labels L fit := framePolyLabelGrowth_reindex A E index L _ (T.labels L fit)

theorem TrackedFamily.reindex {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (T : TrackedFamily V near growth A E) (index : κ → ι) :
    TrackedFamily V near growth (A.reindex index) (fun a => E (index a)) where
  strips := by
    obtain ⟨O, box, tracked⟩ := T.strips
    exact ⟨O.reindex index, box, tracked.reindex index⟩
  angular := T.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (index a)⟩
  taylor := T.taylor.map fun H => ⟨H.constant, H.constant_positive, H.smallJets, fun a => H.real_jet_bound (index a),
    fun L a => H.positive_jet_small L (index a), fun a => H.comparison (index a)⟩
  lifts a := T.lifts (index a)
  power := by
    obtain ⟨p, low, high, same⟩ := T.power
    exact ⟨p, low, high, fun a => same (index a)⟩
  labels L fit := framePolyLabelGrowth_reindex A E index L _ (T.labels L fit)

/-- An answer replies on every family of its request over whole paths whose rules reach down to the cut of their tests,
with the family itself.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–127,223–241`. -/
theorem TrackedRays.reply (P : ScalarAnswers V.carrier C growth) (a : P.Answer) {A : ControlledPacketTests F b (P.working a) ι}
    {O : StripTests n b ι} {box : Set (ComplexSpace n)} (T : TrackedRays V near A O box)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - (P.working a).backstep))
    (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder)) (high : ∀ i, (A.test i).geometry.sidePower ≤ V.power)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) :
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧
      (∀ i, (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog) ∧
      (∀ L, L.Refines (P.working a) → PacketLabelGrowth Y.family Y.evaluation L (growth L)) ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far := by
  have carried : V.carrier.Carries A := V.carrier_carries.mpr ⟨explicit, high, T.references, taylor⟩
  obtain ⟨Y, family, _, grows, far, common, targets, _⟩ := P.reply a ι A angular carried seed
  refine ⟨Y, family, fun i => ?_, grows, far, common, targets⟩
  have own : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
  rw [own, lifts i, (Y.same_inputs i).1]

/-- An answer replies on every tracked family of its request, with the family itself.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–127,223–241`. -/
theorem Tracked.reply (P : ScalarAnswers V.carrier C growth) (a : P.Answer) {A : ControlledPacketTests F b (P.working a) ι}
    {O : StripTests n b ι} {box : Set (ComplexSpace n)} (T : Tracked V near A O box) (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder)) {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    (power : ∀ i, (A.test i).geometry.sidePower = p) (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) :
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧ TrackedFamily V near growth Y.family Y.evaluation ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far := by
  obtain ⟨Y, family, own, grows, far⟩ := T.toTrackedRays.reply P a T.rulesTo angular taylor
    (fun i => (power i).trans_le high) seed lifts
  exact ⟨Y, family, ⟨⟨O, box, family.symm ▸ T⟩, family.symm ▸ angular, family.symm ▸ taylor, own,
    ⟨p, low, high, fun i => (Y.side_power i).trans (power i)⟩, grows⟩, far⟩

/-! ### The histories -/

/-- One tracked test at an answered request with its estimates.
Source: `03-separation.tex:78–112,142–172,1107–1115`; `04-calculus.tex:34–77,95–127,223–241`. -/
structure TrackedState (near : Set (ComplexSpace n)) (P : ScalarAnswers V.carrier C growth) where
  answer : P.Answer
  family : ControlledPacketTests F b (P.working answer) Unit
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  held : TrackedMembers V near growth family evaluation

namespace TrackedState

variable {P : ScalarAnswers V.carrier C growth}

/-- The finite state of a history. -/
def state (h : TrackedState near P) : PacketPathState C := ⟨P.working h.answer, h.family, h.evaluation, h.bounds⟩

/-- One member of a family with the estimates of an answer. -/
def ofMember (a : P.Answer) {A : ControlledPacketTests F b (P.working a) ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (bounds : DifferentiatedPacketBounds A E) (held : TrackedMembers V near growth A E) (i : ι) : TrackedState near P :=
  ⟨a, A.reindex fun _ => i, fun _ => E i, bounds.reindex fun _ => i, held.reindex fun _ => i⟩

set_option maxHeartbeats 1000000 in
/-- A later finite request first chooses the later answer. The test continues on its own path in the later rooms, and the
answer gives the estimates. The retained joins keep their angles and contours, with thinner collars. Every answer is
served: its orders lie below a bound and its angles below the ceiling of the service at that bound.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:91–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem continues (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (h : TrackedState near P)
    (served : ∀ a, S.Below (P.working a)) (Q : PacketRequest m n k b) (later : LaterRequestExtension h.state.request Q) :
    ∃ reached : TrackedState near P, PathContinuationBase h.state Q reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      Q.collarWindowConstant ≤ reached.state.request.collarWindowConstant := by
  let R := P.working h.answer
  let Q' := withPhase Q (R.backstep + 1)
  obtain ⟨a, paid, extension, joins, _⟩ := P.later h.answer Q' (withPhase_later _ later)
  let W := P.working a
  obtain ⟨bound, jetW, taylorW, belowW⟩ := served a
  have word : [] ∈ W.derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨O, box, T⟩ := h.held.strips
  obtain ⟨p, low, high, power⟩ := h.held.power
  obtain ⟨late, explicit⟩ := h.held.explicit ()
  obtain ⟨wait, A, E, nonneg, TA, angularA, forward, starts⟩ :=
    T.exists_receding explicit h.held.angular fun i => (h.evaluation i).flag
  obtain ⟨u₀, values⟩ := T.values_return W.ordinary.larger_open (W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ))
  obtain ⟨powerB, delay, B, seed, lowB, belowP, L, _⟩ := TA.later S anchors forward angularA E
    (fun q => by rw [(starts q).1, (starts q).2.path]; exact h.held.lifts ()) low high
    (fun q => by rw [(starts q).2.sidePower, power ()]) (joins := R.retainedJoins) shorter
    (fun q j here => by
      rw [(starts q).2.epsilon]
      exact ((h.family.test ()).join_epsilon_guard j).trans (extension.2.1 j here))
    bound jetW taylorW belowW P a word (ControlFit.of_refines W.refines_refl) Subset.rfl
    (enter := u₀ - (h.family.test ()).geometry.commonStart)
    (fun q sign j z here after => by
      rw [(starts q).2.domains sign j] at here
      refine values sign j z here.1 ?_
      rw [(starts q).2.start] at after
      linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]) 0
  let B₀ : ControlledPacketTests F b W Unit := B.reindex fun _ => 0
  obtain ⟨Y, family, held, far, common, targets⟩ := Tracked.reply P a (A := B₀) (L.tracked.reindex fun _ : Unit => 0)
    (L.angular.elim fun q hq => ⟨q, hq.1, fun _ => hq.2 0⟩)
    (L.taylor.elim fun H => ⟨⟨H.constant, H.constant_positive, H.smallJets, fun _ => H.real_jet_bound 0,
      fun len _ => H.positive_jet_small len 0, fun _ => H.comparison 0⟩⟩) lowB (belowP.le.trans high) (fun _ => L.side_power 0)
    (fun _ => seed 0) (fun _ => (L.tests.lifts 0).trans (by
      change (E 0).lift = V.mark (B.test 0).path.freeLog
      rw [(starts 0).1, L.path 0, (starts 0).2.path]
      exact h.held.lifts ()))
  let reached : TrackedState near P := ⟨a, Y.family, Y.evaluation, Y.bounds, held.members⟩
  have first := (starts 0).2
  have test : Y.family.test () = B.test 0 := by
    rw [family]
    rfl
  have path : SamePacketPath (h.family.test ()) (Y.family.test ()) := by
    rw [test]
    have start : SamePacketPath (h.family.test ()) (A.test 0) := by
      unfold SamePacketPath
      rw [first.path, first.ordinary]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := start
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := L.tests.path 0
    exact ⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4, a5.trans c5, a6.trans c6⟩
  refine ⟨reached, ⟨(withPhase_refines Q _).trans paid.refines, extension, joins, path, ?_, ?_, fun sign j here => ⟨?_, ?_⟩⟩,
    fun sign j here _ => ?_, paid.collar⟩
  · change (h.family.test ()).workingAnchor ≤ (Y.family.test ()).workingAnchor
    rw [test]
    refine le_trans ?_ (L.anchor 0)
    rw [first.anchor]
    exact le_add_of_nonneg_right (add_nonneg nonneg (Nat.cast_nonneg 0))
  · change (Y.evaluation ()).lift = (h.evaluation ()).lift
    rw [held.lifts (), h.held.lifts (), test, L.path 0, first.path]
  · change (Y.family.test ()).geometry.epsilon j = (h.family.test ()).geometry.epsilon j
    rw [test, L.tests.angles 0 j here, first.epsilon]
  · intro u past _
    change ((Y.family.test ()).geometry.room sign j).start < u at past
    change ((Y.family.test ()).geometry.room sign j).good u = ((h.family.test ()).geometry.room sign j).good u
    rw [test] at past ⊢
    rw [L.tests.contours 0 sign j here u (((B.test 0).geometry.common_start sign j).symm.trans_lt past),
      (first.rooms sign j).2.1]
  · change ((Y.family.test ()).geometry.room sign j).collar ⊆ ((h.family.test ()).geometry.room sign j).collar
    rw [test]
    refine (L.collars 0 sign j here).trans ?_
    rw [first.collars sign j]
    exact inter_subset_left

end TrackedState

#print axioms TrackedRays.reply
#print axioms Tracked.reply
#print axioms TrackedState.continues

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Read the selected answer on the literal restriction of its tracked admission. -/
theorem TrackedRays.reply_of_reserved (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι} (T : TrackedRays V near B O box)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (P.admission a).backstep))
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    (high : ∀ i, (B.test i).geometry.sidePower ≤ V.power)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧
      (∀ i, (Y.evaluation i).lift = V.mark (Y.family.test i).path.freeLog) ∧
      (∀ L, L.Refines (P.working a) → PacketLabelGrowth Y.family Y.evaluation L (growth L)) ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far := by
  have carried : V.carrier.Carries B := V.carrier_carries.mpr ⟨explicit, high, T.references, taylor⟩
  obtain ⟨Y, family, _, grows, far, common, targets, _⟩ := P.reply a ι B angular carried seed
  refine ⟨Y, family, fun i => ?_, grows, far, common, targets⟩
  have own : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
  have liftAt : (seed i).lift = V.mark ((P.reading a B).test i).path.freeLog := lifts i
  rw [own, liftAt, (Y.same_inputs i).1]

/-- The literal reading is tracked on the original strips and keeps the
selected marks, side power and growth. -/
theorem Tracked.reply_of_reserved (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι} (T : Tracked V near B O box)
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C ((P.reading a B).test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ Y : FlagPacketResponse A seed, Y.family = A ∧ TrackedFamily V near growth Y.family Y.evaluation ∧
      ∃ far, CommonFar A far ∧ ResponseAtTargets Y far := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let A := P.reading a B
  have read : Tracked V near A O box := T.of_later (fun _ => rfl) T.ordinary
    (fun i => sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 (B.test i).workingAnchor)
  have readAngular : A.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have readTaylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder) :=
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) taylor
  obtain ⟨Y, family, own, grows, far⟩ := TrackedRays.reply_of_reserved P a T.toTrackedRays T.rulesTo angular taylor
    (fun i => (power i).trans_le high) seed lifts
  exact ⟨Y, family, ⟨⟨O, box, family.symm ▸ read⟩, family.symm ▸ readAngular, family.symm ▸ readTaylor, own,
    ⟨p, low, high, fun i => (Y.side_power i).trans (power i)⟩, grows⟩, far⟩

/-- Read tracked rays on the literal request when each path has its own marked continuation. -/
theorem TrackedRays.members_of_reserved (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι} (T : TrackedRays V near B O box)
    (rules : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (P.admission a).backstep))
    (explicit : ∀ i, ∃ t, ExplicitPath (B.test i).path t)
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C (B.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog) :
    let A := P.reading a B
    ∃ E : ∀ i, PacketEvaluation C (A.test i), Nonempty (DifferentiatedPacketBounds A E) ∧
      TrackedMembers V near growth A E := by
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let A := P.reading a B
  have later (i : ι) : (B.test i).workingAnchor - (P.admission a).backstep ≤
      (A.test i).workingAnchor - (P.working a).backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  have read : TrackedRays V near A O box := T.of_later (fun _ => rfl) T.ordinary later
  have readRules (i : ι) : ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - (P.working a).backstep) :=
    (rules i).mono (later i)
  have readAngular : A.InAngularRooms :=
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have readTaylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder) :=
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) taylor
  obtain ⟨Y, family, own, grows, _⟩ := TrackedRays.reply_of_reserved P a T rules angular taylor
    (fun i => (power i).trans_le high) (fun i => weakenFlag (seed i) fit) lifts
  have held : TrackedMembers V near growth Y.family Y.evaluation :=
    ⟨⟨O, box, family.symm ▸ read⟩, family.symm ▸ explicit, family.symm ▸ readRules,
      family.symm ▸ readAngular, family.symm ▸ readTaylor, own,
      ⟨p, low, high, fun i => (Y.side_power i).trans (power i)⟩, grows⟩
  have moved : ∀ (A' : ControlledPacketTests F b (P.working a) ι) (_ : Y.family = A'),
      ∃ E : ∀ i, PacketEvaluation C (A'.test i), Nonempty (DifferentiatedPacketBounds A' E) ∧
        TrackedMembers V near growth A' E := by
    rintro _ rfl
    exact ⟨Y.evaluation, ⟨Y.bounds⟩, held⟩
  exact moved A family

#print axioms TrackedRays.members_of_reserved

/-- A reached history stores the literal reading and its bounds at the selected answer. -/
structure PreparedTrackedState (near : Set (ComplexSpace n)) (P : PreparedScalarAnswers V.carrier C growth) where
  answer : P.Answer
  family : ControlledPacketTests F b (P.working answer) Unit
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  held : TrackedMembers V near growth family evaluation

namespace PreparedTrackedState

variable {P : PreparedScalarAnswers V.carrier C growth}

def state (h : PreparedTrackedState near P) : PacketPathState C :=
  ⟨P.working h.answer, h.family, h.evaluation, h.bounds⟩

def ofMember (a : P.Answer) {A : ControlledPacketTests F b (P.working a) ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (bounds : DifferentiatedPacketBounds A E)
    (held : TrackedMembers V near growth A E) (i : ι) : PreparedTrackedState near P :=
  ⟨a, A.reindex fun _ => i, fun _ => E i, bounds.reindex fun _ => i, held.reindex fun _ => i⟩

variable {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

set_option maxHeartbeats 1000000 in
/-- A later finite request first chooses the later answer. The test continues on its own path in the later rooms, and the
answer gives the estimates. The retained joins keep their angles and contours, with thinner collars. Every answer is
served: its orders lie below a bound and its angles below the ceiling of the service at that bound.
Source: `02-flags.tex:288–364,581–634`; `03-separation.tex:91–112,142–172,187–205,1107–1115,1211–1287`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem continues (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (h : PreparedTrackedState near P)
    (served : ∀ a, S.Below (P.admission a)) (Q : PacketRequest m n k b) (later : LaterRequestExtension h.state.request Q) :
    ∃ reached : PreparedTrackedState near P, PathContinuationBase h.state Q reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      Q.collarWindowConstant ≤ reached.state.request.collarWindowConstant := by
  let R := P.working h.answer
  let Q' := withPhase Q (R.backstep + 1)
  obtain ⟨a, paid, extension, joins, _⟩ := P.later h.answer Q' (withPhase_later _ later)
  let W := P.admission a
  let readFit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  obtain ⟨bound, jetW, taylorW, belowW⟩ := served a
  have word : [] ∈ (P.working a).derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  have shorter : R.backstep < W.backstep :=
    (lt_add_one _).trans_le (((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1).trans
      (le_add_of_nonneg_right (P.reserve_nonnegative a)))
  obtain ⟨O, box, T⟩ := h.held.strips
  obtain ⟨p, low, high, power⟩ := h.held.power
  obtain ⟨late, explicit⟩ := h.held.explicit ()
  obtain ⟨wait, A, E, nonneg, TA, angularA, forward, starts⟩ :=
    T.exists_receding explicit h.held.angular fun i => (h.evaluation i).flag
  obtain ⟨u₀, values⟩ := T.values_return W.ordinary.larger_open (W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ))
  obtain ⟨powerB, delay, B, seed, lowB, belowP, L, _⟩ := TA.later_with_phase S anchors forward angularA E
    (fun q => by rw [(starts q).1, (starts q).2.path]; exact h.held.lifts ()) low high
    (fun q => by rw [(starts q).2.sidePower, power ()]) (joins := R.retainedJoins) shorter
    (fun q j here => by
      rw [(starts q).2.epsilon]
      exact ((h.family.test ()).join_epsilon_guard j).trans (extension.2.1 j here))
    bound jetW taylorW belowW (horizontalPhase_belowSide_of_reserved P a word) (ControlFit.of_refines W.refines_refl) Subset.rfl
    (enter := u₀ - (h.family.test ()).geometry.commonStart)
    (fun q sign j z here after => by
      rw [(starts q).2.domains sign j] at here
      refine values sign j z here.1 ?_
      rw [(starts q).2.start] at after
      linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)]) 0
  let B₀ : ControlledPacketTests F b W Unit := B.reindex fun _ => 0
  obtain ⟨Y, family, held, far, common, targets⟩ := Tracked.reply_of_reserved P a (B := B₀) (L.tracked.reindex fun _ : Unit => 0)
    (L.angular.elim fun q hq => ⟨q, hq.1, fun _ => hq.2 0⟩)
    (L.taylor.elim fun H => ⟨⟨H.constant, H.constant_positive, H.smallJets, fun _ => H.real_jet_bound 0,
      fun len _ => H.positive_jet_small len 0, fun _ => H.comparison 0⟩⟩) lowB (belowP.le.trans high) (fun _ => L.side_power 0)
    (fun _ => weakenFlag (seed 0) readFit) (fun _ => (L.tests.lifts 0).trans (by
      change (E 0).lift = V.mark (B.test 0).path.freeLog
      rw [(starts 0).1, L.path 0, (starts 0).2.path]
      exact h.held.lifts ()))
  let reached : PreparedTrackedState near P := ⟨a, Y.family, Y.evaluation, Y.bounds, held.members⟩
  have first := (starts 0).2
  have test : Y.family.test () = (B.test 0).weaken readFit := by
    rw [family]
    rfl
  have path : SamePacketPath (h.family.test ()) (Y.family.test ()) := by
    rw [test]
    change SamePacketPath (h.family.test ()) (B.test 0)
    have start : SamePacketPath (h.family.test ()) (A.test 0) := by
      unfold SamePacketPath
      rw [first.path, first.ordinary]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := start
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := L.tests.path 0
    exact ⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4, a5.trans c5, a6.trans c6⟩
  refine ⟨reached, ⟨(withPhase_refines Q _).trans paid.refines, extension, joins, path, ?_, ?_, fun sign j here => ⟨?_, ?_⟩⟩,
    fun sign j here _ => ?_, paid.collar⟩
  · change (h.family.test ()).workingAnchor ≤ (Y.family.test ()).workingAnchor
    rw [test]
    refine le_trans ?_ (L.anchor 0)
    rw [first.anchor]
    exact le_add_of_nonneg_right (add_nonneg nonneg (Nat.cast_nonneg 0))
  · change (Y.evaluation ()).lift = (h.evaluation ()).lift
    rw [held.lifts (), h.held.lifts (), test]
    change V.mark (B.test 0).path.freeLog = V.mark (h.family.test ()).path.freeLog
    rw [L.path 0, first.path]
  · change (Y.family.test ()).geometry.epsilon j = (h.family.test ()).geometry.epsilon j
    rw [test]
    change (B.test 0).geometry.epsilon j = (h.family.test ()).geometry.epsilon j
    rw [L.tests.angles 0 j here, first.epsilon]
  · intro u past _
    change ((Y.family.test ()).geometry.room sign j).start < u at past
    change ((Y.family.test ()).geometry.room sign j).good u = ((h.family.test ()).geometry.room sign j).good u
    rw [test] at past ⊢
    have laterCut : (B.test 0).geometry.commonStart ≤ ((B.test 0).weaken readFit).geometry.commonStart :=
      (B.test 0).commonStart_le_weakenCut readFit
    have after : (B.test 0).geometry.commonStart < u :=
      laterCut.trans_lt ((((B.test 0).weaken readFit).geometry.common_start sign j).symm.trans_lt past)
    change ((B.test 0).geometry.room sign j).good u = ((h.family.test ()).geometry.room sign j).good u
    rw [L.tests.contours 0 sign j here u after, (first.rooms sign j).2.1]
  · change ((Y.family.test ()).geometry.room sign j).collar ⊆ ((h.family.test ()).geometry.room sign j).collar
    rw [test]
    intro z hz
    have point : z ∈ ((B.test 0).geometry.room sign j).collar :=
      ⟨(B.test 0).weaken_domain_subset readFit hz.1, hz.2⟩
    have old := L.collars 0 sign j here point
    rw [first.collars sign j] at old
    exact old.1


#print axioms continues

end PreparedTrackedState

#print axioms TrackedRays.reply_of_reserved
#print axioms Tracked.reply_of_reserved
#print axioms PreparedTrackedState.ofMember

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
