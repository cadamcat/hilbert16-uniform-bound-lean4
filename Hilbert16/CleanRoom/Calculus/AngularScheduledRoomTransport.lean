import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCappedScalarLater
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularScheduledWindowFit
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The finite schedule in its common ordinary window

A smaller ordinary room and a common cap restrict access to the
same selected phase replies. The selected transition data are unchanged.
Source: 03-separation.tex:91–112,142–147,1053–1115;
04-calculus.tex:34–77,223–241,505–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}
  {P P' : PreparedScalarAnswers carrier Out growth}

/-- Restrict the ordinary box and cap the admissible angles of a
working request. -/
def scheduledWindowRequest (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (R.lowerAngles cap positive).withRoom O

private theorem refines_scheduledWindowRequest {R Q : PacketRequest m n k b}
    (h : R.Refines Q) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    (scheduledWindowRequest O cap positive R).Refines (scheduledWindowRequest O cap positive Q) := by
  obtain ⟨labels, joins, words, uses, side, angles, transitions, normalizations, jet, taylor, backstep,
    _, _, domains⟩ := h
  exact ⟨labels, joins, words, uses, side, fun j => min_le_min_right _ (angles j), transitions, normalizations,
    jet, taylor, backstep, subset_rfl, subset_rfl, domains⟩

private theorem later_scheduledWindowRequest {R Q : PacketRequest m n k b}
    (h : LaterRequestExtension R Q) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    LaterRequestExtension (scheduledWindowRequest O cap positive R) (scheduledWindowRequest O cap positive Q) :=
  ⟨refines_scheduledWindowRequest h.1 O cap positive, fun j inJoins => min_le_min_right _ (h.2.1 j inJoins), h.2.2⟩

private theorem firstLeafRootRequest_scheduledWindowRequest (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (R : PacketRequest m n k b) (ell : Space m) :
    firstLeafRootRequest F (scheduledWindowRequest O cap positive R) ell =
      scheduledWindowRequest O cap positive (firstLeafRootRequest F R ell) := rfl

private theorem childRequestAt_scheduledWindowRequest (O : OrdinaryRoom n b) (cap : Fin m → ℝ)
    (positive : ∀ j, 0 < cap j) (R : PacketRequest m n k b) (p : Fin m) (ell : Space m)
    (a ε : ℝ) (ε0 : 0 < ε) :
    childRequestAt Out (scheduledWindowRequest O cap positive R) p ell a ε ε0 =
      scheduledWindowRequest O cap positive (childRequestAt Out R p ell a ε ε0) := by
  have angles : (childRequestAt Out (scheduledWindowRequest O cap positive R) p ell a ε ε0).maximumJoinEpsilon =
      (scheduledWindowRequest O cap positive (childRequestAt Out R p ell a ε ε0)).maximumJoinEpsilon := by
    funext j
    by_cases same : j = p
    · subst j
      simp only [childRequestAt, scheduledWindowRequest, PacketRequest.lowerAngles, PacketRequest.withRoom, if_true]
      exact min_right_comm _ _ _
    · simp [childRequestAt, scheduledWindowRequest, PacketRequest.lowerAngles, PacketRequest.withRoom, same]
  unfold childRequestAt scheduledWindowRequest PacketRequest.lowerAngles PacketRequest.withRoom at angles ⊢
  congr 1

/-- Keep the phase choice when both working cuts are reboxed and their
admissible angles are capped. -/
def PreparedPhaseSelection.onWindow {parent : P.Answer} {ask : PacketRequest m n k b}
    (S : PreparedPhaseSelection P parent ask) (parent' answer' : P'.Answer)
    (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (hp : P'.working parent' = scheduledWindowRequest O cap positive (P.working parent))
    (ha : P'.working answer' = scheduledWindowRequest O cap positive (P.working S.answer))
    (inside : O.larger ⊆ ask.ordinary.larger) :
    PreparedPhaseSelection P' parent' (scheduledWindowRequest O cap positive ask) where
  answer := answer'
  paid := by
    rw [hp, ha]
    exact ⟨refines_scheduledWindowRequest S.paid.refines O cap positive, S.paid.buffers, S.paid.safe, S.paid.collar⟩
  extension := by
    rw [hp, ha]
    exact later_scheduledWindowRequest S.extension O cap positive
  joins := by
    rw [ha]
    exact S.joins
  fit := by
    rw [ha]
    exact subset_rfl
  ordinary := by
    rw [hp, ha]
    have room := closure_mono inside
    exact ⟨fun sign label last added => room.trans (S.ordinary.1 sign label last added),
      fun U used fresh => room.trans (S.ordinary.2.1 U used fresh),
      fun U fresh => room.trans (S.ordinary.2.2 U fresh)⟩

private theorem PreparedPhaseSelection.cast_answer {parent : P.Answer} {ask ask' : PacketRequest m n k b}
    (same : ask = ask') (S : PreparedPhaseSelection P parent ask) :
    (same ▸ S : PreparedPhaseSelection P parent ask').answer = S.answer := by
  cases same
  rfl

private def PreparedPhaseSelection.childOnWindow
    {parent : P.Answer} {p : Fin m} {ell : Space m} {c : ℝ}
    (S : PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
    (parent' answer' : P'.Answer) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (hp : P'.working parent' = scheduledWindowRequest O cap positive (P.working parent))
    (ha : P'.working answer' = scheduledWindowRequest O cap positive (P.working S.answer))
    (inside : O.larger ⊆ (P.working parent).ordinary.larger) :
    {T : PreparedPhaseSelection P' parent' (childRequestAt Out (P'.working parent') p ell c 1 one_pos) //
      T.answer = answer'} := by
  have asks : childRequestAt Out (P'.working parent') p ell c 1 one_pos =
      scheduledWindowRequest O cap positive (childRequestAt Out (P.working parent) p ell c 1 one_pos) := by
    rw [hp, childRequestAt_scheduledWindowRequest]
  let T := S.onWindow parent' answer' O cap positive hp ha inside
  exact ⟨asks.symm ▸ T, PreparedPhaseSelection.cast_answer asks.symm T⟩

private theorem PreparedFinitePrefixSchedule.parent_mem {seed a : P.Answer} {ell : Space m} {p : Fin m}
    (S : PreparedFinitePrefixSchedule P seed ell p a) : a ∈ S.answers := by
  classical
  cases S <;> simp [PreparedFinitePrefixSchedule.answers]

private theorem PreparedFinitePrefixSchedule.cast_answers {seed a a' : P.Answer} {ell : Space m} {p : Fin m}
    (same : a = a') (S : PreparedFinitePrefixSchedule P seed ell p a) :
    (same ▸ S : PreparedFinitePrefixSchedule P seed ell p a').answers = S.answers := by
  cases same
  rfl

set_option maxHeartbeats 5500000 in
/-- Refit the entire scheduled prefix without asking for another
scalar answer. -/
def PreparedFinitePrefixSchedule.onWindow {seed a : P.Answer} {ell : Space m} {p : Fin m}
    (S : PreparedFinitePrefixSchedule P seed ell p a) (map : P.Answer → P'.Answer)
    (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (working : ∀ h ∈ S.answers, P'.working (map h) = scheduledWindowRequest O cap positive (P.working h))
    (inside : ∀ h ∈ S.answers, O.larger ⊆ (P.working h).ordinary.larger) :
    { T : PreparedFinitePrefixSchedule P' (map seed) ell p (map a) //
      ∀ h ∈ T.answers, ∃ original ∈ S.answers, map original = h } := by
  classical
  induction S with
  | first root =>
      have seedMem : seed ∈ (PreparedFinitePrefixSchedule.first root).answers := by
        simp [PreparedFinitePrefixSchedule.answers]
      have answerMem : root.answer ∈ (PreparedFinitePrefixSchedule.first root).answers := by
        simp [PreparedFinitePrefixSchedule.answers]
      have seedWork := working seed seedMem
      have rootWork := working root.answer answerMem
      have asks : firstLeafRootRequest F (P'.working (map seed)) ell =
          scheduledWindowRequest O cap positive (firstLeafRootRequest F (P.working seed) ell) := by
        rw [seedWork, firstLeafRootRequest_scheduledWindowRequest]
      let fit := root.onWindow (map seed) (map root.answer) O cap positive seedWork rootWork (inside seed seedMem)
      let moved : PreparedPhaseSelection P' (map seed) (firstLeafRootRequest F (P'.working (map seed)) ell) := asks.symm ▸ fit
      have same : moved.answer = map root.answer := PreparedPhaseSelection.cast_answer asks.symm fit
      refine ⟨same ▸ PreparedFinitePrefixSchedule.first moved, fun h selected => ?_⟩
      rw [PreparedFinitePrefixSchedule.cast_answers, PreparedFinitePrefixSchedule.answers] at selected
      rcases Finset.mem_insert.mp selected with rfl | singleton
      · exact ⟨seed, seedMem, rfl⟩
      · exact ⟨root.answer, answerMem, same.symm.trans ((Finset.mem_singleton.mp singleton).symm)⟩
  | @advance j parent hp previous siblings along ih =>
      have prior (h : P.Answer) (used : h ∈ previous.answers) :
          h ∈ (PreparedFinitePrefixSchedule.advance hp previous siblings along).answers := by
        simp only [PreparedFinitePrefixSchedule.answers, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl used)
      have parentMem := prior parent previous.parent_mem
      have mainMem : along.answer ∈ (PreparedFinitePrefixSchedule.advance hp previous siblings along).answers := by
        simp [PreparedFinitePrefixSchedule.answers]
      let later := along.childOnWindow (map parent) (map along.answer) O cap positive
        (working _ parentMem) (working _ mainMem) (inside _ parentMem)
      let earlier (c : ℝ) (used : c ∈ earlierChildSet Out j ell (ell j)) :=
        (siblings c used).childOnWindow (map parent) (map (siblings c used).answer) O cap positive
          (working _ parentMem) (working _ (by
            simp only [PreparedFinitePrefixSchedule.answers, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inr (PreparedFinitePrefixSchedule.sibling_mem j parent ell siblings used))))
          (inside _ parentMem)
      have prefixFit := ih (fun h used => working h (prior h used)) (fun h used => inside h (prior h used))
      let out := PreparedFinitePrefixSchedule.advance hp prefixFit.val (fun c used => (earlier c used).val) later.val
      refine ⟨later.property ▸ out, fun h selected => ?_⟩
      rw [PreparedFinitePrefixSchedule.cast_answers] at selected
      change h ∈ insert later.val.answer (prefixFit.val.answers ∪
        PreparedFinitePrefixSchedule.siblingAnswers (fun c used => (earlier c used).val)) at selected
      rcases Finset.mem_insert.mp selected with rfl | remaining
      · exact ⟨along.answer, mainMem, later.property.symm⟩
      rcases Finset.mem_union.mp remaining with earlierBand | sibling
      · obtain ⟨original, used, same⟩ := prefixFit.property h earlierBand
        exact ⟨original, prior original used, same⟩
      · obtain ⟨key, _, same⟩ := Finset.mem_image.mp sibling
        let used : key.val ∈ earlierChildSet Out j ell (ell j) := (Set.Finite.mem_toFinset _).mp key.property
        refine ⟨(siblings key.val used).answer, ?_, (earlier key.val used).property.symm.trans same⟩
        simp only [PreparedFinitePrefixSchedule.answers, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (PreparedFinitePrefixSchedule.sibling_mem j parent ell siblings used))

/-- Refit the prefix, its last earlier children and the final donor on
the same window. -/
def PreparedNegativeLabelSchedule.onWindow {seed : P.Answer} {ell : Space m} {p : Fin m} {a : ℝ}
    (S : PreparedNegativeLabelSchedule P seed ell p a) (map : P.Answer → P'.Answer)
    (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (working : ∀ h ∈ S.answers, P'.working (map h) = scheduledWindowRequest O cap positive (P.working h))
    (inside : ∀ h ∈ S.answers, O.larger ⊆ (P.working h).ordinary.larger) :
    { T : PreparedNegativeLabelSchedule P' (map seed) ell p a //
      ∀ h ∈ T.answers, ∃ original ∈ S.answers, map original = h } := by
  classical
  have parentMem := S.prefix_mem S.prefixSchedule.parent_mem
  let prefixFit := S.prefixSchedule.onWindow map O cap positive
    (fun h selected => working h (S.prefix_mem selected)) (fun h selected => inside h (S.prefix_mem selected))
  let prior (c : ℝ) (selected : c ∈ earlierChildSet Out p ell a) :=
    (S.earlier c selected).childOnWindow (map S.parent) (map (S.earlier c selected).answer) O cap positive
      (working _ parentMem) (working _ (S.earlier_mem selected)) (inside _ parentMem)
  let donor := S.donor.childOnWindow (map S.parent) (map S.donor.answer) O cap positive
    (working _ parentMem) (working _ S.donor_mem) (inside _ parentMem)
  let T : PreparedNegativeLabelSchedule P' (map seed) ell p a :=
    ⟨map S.parent, prefixFit.val, fun c selected => (prior c selected).val, donor.val⟩
  refine ⟨T, fun h selected => ?_⟩
  rcases Finset.mem_insert.mp selected with rfl | remaining
  · exact ⟨S.donor.answer, S.donor_mem, donor.property.symm⟩
  rcases Finset.mem_union.mp remaining with previous | sibling
  · obtain ⟨original, used, same⟩ := prefixFit.property h previous
    exact ⟨original, S.prefix_mem used, same⟩
  · obtain ⟨key, _, same⟩ := Finset.mem_image.mp sibling
    let used : key.val ∈ earlierChildSet Out p ell a := (Set.Finite.mem_toFinset _).mp key.property
    exact ⟨(S.earlier key.val used).answer, S.earlier_mem used, (prior key.val used).property.symm.trans same⟩

set_option maxHeartbeats 6500000 in
/-- The fitted answers have their actual working cuts and all use the
same bounded chart service. -/
theorem PreparedNegativeLabelSchedule.exists_fittedSchedule {seed : P.Answer} {ell : Space m} {p : Fin m} {a : ℝ}
    (S : PreparedNegativeLabelSchedule P seed ell p a)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cutoffs : ∀ h ε, P.PreciseAtWithCutoffs h ε 0 0)
    (rebox : ∀ h : P.Answer, ∀ O : OrdinaryRoom n b, O.smaller ⊆ (P.working h).ordinary.smaller →
      O.larger ⊆ (P.working h).ordinary.larger → ∃ h', P.working h' = (P.working h).withRoom O)
    {K : PacketCore Tag F n b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {depth : RayDepth K}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood K U ∧ WindowBackgroundsIn K U order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood K U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith K mark order power U depth jets Q) :
    ∃ (U : Set (ComplexSpace n)) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (jets : ℕ)
      (positive : ∀ j, 0 < cap j),
      let P' := P.withAngularCap shape cutoffs cap positive
      ∃ (seed' : P'.Answer) (S' : PreparedNegativeLabelSchedule P' seed' ell p a),
        RealNeighbourhood K U ∧ O.larger ⊆ U ∧ WindowBackgroundsIn K U order ∧
        (P'.working seed').retainedJoins = (P.working seed).retainedJoins ∧
        (P'.working seed').taylorOrder = (P.working seed).taylorOrder ∧
        ∀ h ∈ S'.answers, (P'.working h).ordinary = O ∧
          WindowServesRoomsWith K mark order power U depth jets (P'.admission h) := by
  classical
  obtain ⟨U, O, cap, jets, room, within, positive, background, served⟩ := S.exists_windowFit backgrounds windows
  let P' := P.withAngularCap shape cutoffs cap positive
  have fits (h : P.Answer) (used : h ∈ S.answers) : ∃ h', P.working h' = (P.working h).withRoom O :=
    rebox h O (served h used).1 (served h used).2.1
  let map (h : P.Answer) : P'.Answer := if used : h ∈ S.answers then (fits h used).choose else h
  have original (h : P.Answer) (used : h ∈ S.answers) : P.working (map h) = (P.working h).withRoom O := by
    rw [show map h = (fits h used).choose from dif_pos used]
    exact (fits h used).choose_spec
  have working (h : P.Answer) (used : h ∈ S.answers) :
      P'.working (map h) = scheduledWindowRequest O cap positive (P.working h) := by
    change (P.working (map h)).lowerAngles cap positive = _
    rw [original h used]
    rfl
  let fitted := S.onWindow map O cap positive working (fun h used => (served h used).2.1)
  have seedWork := working seed S.seed_mem
  have seedJoins := congrArg (fun Q : PacketRequest m n k b => Q.retainedJoins) seedWork
  have seedOrder := congrArg (fun Q : PacketRequest m n k b => Q.taylorOrder) seedWork
  refine ⟨U, O, cap, jets, positive, map seed, fitted.val, room, within, background, seedJoins, seedOrder, ?_⟩
  intro h used
  obtain ⟨old, memOld, rfl⟩ := fitted.property h used
  have chosen := working old memOld
  refine ⟨congrArg PacketRequest.ordinary chosen, (served old memOld).2.2 (P'.admission (map old)) ?_ ?_ ?_⟩
  · change (P'.working (map old)).jetOrder = (P.working old).jetOrder
    rw [chosen]
    rfl
  · change (P'.working (map old)).taylorOrder = (P.working old).taylorOrder
    rw [chosen]
    rfl
  · intro j
    change (P'.working (map old)).maximumJoinEpsilon j ≤ cap j
    rw [chosen]
    exact min_le_right _ _

#print axioms PreparedPhaseSelection.onWindow
#print axioms PreparedFinitePrefixSchedule.onWindow
#print axioms PreparedNegativeLabelSchedule.onWindow
#print axioms PreparedNegativeLabelSchedule.exists_fittedSchedule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
