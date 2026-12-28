import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFiniteLabelChoices
import Hilbert16.CleanRoom.Calculus.ScheduledFinitePhase
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # One box and one set of caps for the finite derivative calculation

After selection take the intersection of the finitely many ordinary
neighbourhoods and the minimum of the window cap and all the selected
ceilings. Every earlier join is then held at its exact angle.
Source: `03-separation.tex:91–112,142–147,191–205,1053–1115`;
`04-calculus.tex:34–77,223–241,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}
  {P P' : ScheduledScalarData carrier Out growth}

open private refines_scheduledWindowRequest later_scheduledWindowRequest
  firstLeafRootRequest_scheduledWindowRequest childRequestAt_scheduledWindowRequest
  from Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport

open private ScheduledPhaseSelection.cast_answer ScheduledPrefix.cast_answers
  from Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow

private def FinitePhase.childOnWindow
    {parent : P.Answer} {p : Fin m} {ell : Space m} {c : ℝ}
    (S : FinitePhase P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
    (parent' answer' : P'.Answer) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (hp : P'.working parent' = scheduledWindowRequest O cap positive (P.working parent))
    (ha : P'.working answer' = scheduledWindowRequest O cap positive (P.working S.answer))
    (fitted : O.larger ⊆ (P.working S.answer).ordinary.larger ∧
      ∀ j, cap j ≤ (P.working S.answer).maximumJoinEpsilon j) :
    {T : ScheduledPhaseSelection P' parent' (childRequestAt Out (P'.working parent') p ell c 1 one_pos) //
      T.answer = answer'} := by
  have asks : childRequestAt Out (P'.working parent') p ell c 1 one_pos =
      scheduledWindowRequest O cap positive (childRequestAt Out (P.working parent) p ell c 1 one_pos) := by
    rw [hp, childRequestAt_scheduledWindowRequest]
  let T := S.onWindow parent' answer' O cap positive hp ha fitted.1 fitted.2
  exact ⟨asks.symm ▸ T, ScheduledPhaseSelection.cast_answer asks.symm T⟩

private theorem FinitePhasePrefix.parent_mem {seed a : P.Answer} {ell : Space m} {p : Fin m}
    (S : FinitePhasePrefix P seed ell p a) : a ∈ S.answers := by
  classical
  cases S <;> simp [FinitePhasePrefix.answers]

set_option maxHeartbeats 5500000 in
/-- Refit the entire scheduled prefix without asking for another
scalar answer. -/
def FinitePhasePrefix.onWindow {seed a : P.Answer} {ell : Space m} {p : Fin m}
    (S : FinitePhasePrefix P seed ell p a) (map : P.Answer → P'.Answer)
    (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (working : ∀ h ∈ S.answers, P'.working (map h) = scheduledWindowRequest O cap positive (P.working h))
    (fits : ∀ h ∈ S.answers, O.larger ⊆ (P.working h).ordinary.larger ∧
      ∀ j, cap j ≤ (P.working h).maximumJoinEpsilon j) :
    { T : ScheduledPrefix P' (map seed) ell p (map a) //
      ∀ h ∈ T.answers, ∃ original ∈ S.answers, map original = h } := by
  classical
  induction S with
  | first root =>
      have seedMem : seed ∈ (FinitePhasePrefix.first root).answers := by
        simp [FinitePhasePrefix.answers]
      have answerMem : root.answer ∈ (FinitePhasePrefix.first root).answers := by
        simp [FinitePhasePrefix.answers]
      have seedWork := working seed seedMem
      have rootWork := working root.answer answerMem
      have asks : firstLeafRootRequest F (P'.working (map seed)) ell =
          scheduledWindowRequest O cap positive (firstLeafRootRequest F (P.working seed) ell) := by
        rw [seedWork, firstLeafRootRequest_scheduledWindowRequest]
      let fit := root.onWindow (map seed) (map root.answer) O cap positive seedWork rootWork (fits _ answerMem).1 (fits _ answerMem).2
      let moved : ScheduledPhaseSelection P' (map seed) (firstLeafRootRequest F (P'.working (map seed)) ell) := asks.symm ▸ fit
      have same : moved.answer = map root.answer := ScheduledPhaseSelection.cast_answer asks.symm fit
      refine ⟨same ▸ ScheduledPrefix.first moved, fun h selected => ?_⟩
      rw [ScheduledPrefix.cast_answers, ScheduledPrefix.answers] at selected
      rcases Finset.mem_insert.mp selected with rfl | singleton
      · exact ⟨seed, seedMem, rfl⟩
      · exact ⟨root.answer, answerMem, same.symm.trans ((Finset.mem_singleton.mp singleton).symm)⟩
  | @advance j parent hp previous siblings along ih =>
      have prior (h : P.Answer) (used : h ∈ previous.answers) :
          h ∈ (FinitePhasePrefix.advance hp previous siblings along).answers := by
        simp only [FinitePhasePrefix.answers, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl used)
      have parentMem := prior parent previous.parent_mem
      have mainMem : along.answer ∈ (FinitePhasePrefix.advance hp previous siblings along).answers := by
        simp [FinitePhasePrefix.answers]
      let later := along.childOnWindow (map parent) (map along.answer) O cap positive
        (working _ parentMem) (working _ mainMem) (fits _ mainMem)
      have siblingMem (c : ℝ) (used : c ∈ earlierChildSet Out j ell (ell j)) :
          (siblings c used).answer ∈ (FinitePhasePrefix.advance hp previous siblings along).answers := by
        simp only [FinitePhasePrefix.answers, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (FinitePhasePrefix.sibling_mem j parent ell siblings used))
      let earlier (c : ℝ) (used : c ∈ earlierChildSet Out j ell (ell j)) :=
        (siblings c used).childOnWindow (map parent) (map (siblings c used).answer) O cap positive
          (working _ parentMem) (working _ (siblingMem c used)) (fits _ (siblingMem c used))
      have prefixFit := ih (fun h used => working h (prior h used)) (fun h used => fits h (prior h used))
      let out := ScheduledPrefix.advance hp prefixFit.val (fun c used => (earlier c used).val) later.val
      refine ⟨later.property ▸ out, fun h selected => ?_⟩
      rw [ScheduledPrefix.cast_answers] at selected
      change h ∈ insert later.val.answer (prefixFit.val.answers ∪
        ScheduledPrefix.siblingAnswers (fun c used => (earlier c used).val)) at selected
      rcases Finset.mem_insert.mp selected with rfl | remaining
      · exact ⟨along.answer, mainMem, later.property.symm⟩
      rcases Finset.mem_union.mp remaining with earlierBand | sibling
      · obtain ⟨original, used, same⟩ := prefixFit.property h earlierBand
        exact ⟨original, prior original used, same⟩
      · obtain ⟨key, _, same⟩ := Finset.mem_image.mp sibling
        let used : key.val ∈ earlierChildSet Out j ell (ell j) := (Set.Finite.mem_toFinset _).mp key.property
        refine ⟨(siblings key.val used).answer, ?_, (earlier key.val used).property.symm.trans same⟩
        simp only [FinitePhasePrefix.answers, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (FinitePhasePrefix.sibling_mem j parent ell siblings used))

/-- Refit the prefix, its last earlier children and the final donor on
the same window. -/
def FiniteLabelChoices.onWindow {seed : P.Answer} {ell : Space m} {p : Fin m} {a : ℝ}
    (S : FiniteLabelChoices P seed ell p a) (map : P.Answer → P'.Answer)
    (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (working : ∀ h ∈ S.answers, P'.working (map h) = scheduledWindowRequest O cap positive (P.working h))
    (fits : ∀ h ∈ S.answers, O.larger ⊆ (P.working h).ordinary.larger ∧
      ∀ j, cap j ≤ (P.working h).maximumJoinEpsilon j) :
    { T : ScheduledNegativeLabel P' (map seed) ell p a //
      ∀ h ∈ T.answers, ∃ original ∈ S.answers, map original = h } := by
  classical
  have parentMem := S.prefix_mem S.prefixSchedule.parent_mem
  let prefixFit := S.prefixSchedule.onWindow map O cap positive
    (fun h selected => working h (S.prefix_mem selected)) (fun h selected => fits h (S.prefix_mem selected))
  let prior (c : ℝ) (selected : c ∈ earlierChildSet Out p ell a) :=
    (S.earlier c selected).childOnWindow (map S.parent) (map (S.earlier c selected).answer) O cap positive
      (working _ parentMem) (working _ (S.earlier_mem selected)) (fits _ (S.earlier_mem selected))
  let donor := S.donor.childOnWindow (map S.parent) (map S.donor.answer) O cap positive
    (working _ parentMem) (working _ S.donor_mem) (fits _ S.donor_mem)
  let T : ScheduledNegativeLabel P' (map seed) ell p a :=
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
theorem FiniteLabelChoices.exists_fittedSchedule {seed : P.Answer} {ell : Space m} {p : Fin m} {a : ℝ}
    (S : FiniteLabelChoices P seed ell p a)
    (source : ScheduledSourceBounds m b)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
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
      let P' := P.withAngularCap shape cap positive
      ∃ (seed' : P'.Answer) (S' : ScheduledNegativeLabel P' seed' ell p a),
        U ⊆ source.area ∧ (∀ j, cap j ≤ source.ceiling j) ∧
        RealNeighbourhood K U ∧ O.larger ⊆ U ∧ WindowBackgroundsIn K U order ∧
        (P'.working seed').retainedJoins = (P.working seed).retainedJoins ∧
        (P'.working seed').taylorOrder = (P.working seed).taylorOrder ∧
        ∀ h ∈ S'.answers, (P'.working h).ordinary = O ∧
          WindowServesRoomsWith K mark order power U depth jets (P'.admission h) := by
  classical
  obtain ⟨U, O, limit, jets, sub, low, room, within, limit0, background, served⟩ :=
    P.windowFit seed S.answers source backgrounds windows
  let values (j : Fin m) :=
    insert (limit j) (S.answers.image fun h => (P.working h).maximumJoinEpsilon j)
  let cap (j : Fin m) := (values j).min' (Finset.insert_nonempty _ _)
  have positive (j : Fin m) : 0 < cap j := by
    refine (Finset.lt_min'_iff _ _).mpr fun r hr => ?_
    rcases Finset.mem_insert.mp hr with rfl | old
    · exact limit0 j
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp old
      exact (P.working h).maximumJoinEpsilon_positive j
  have withinLimit (j : Fin m) : cap j ≤ limit j := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have withinAnswers (h : P.Answer) (used : h ∈ S.answers) (j : Fin m) :
      cap j ≤ (P.working h).maximumJoinEpsilon j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ used))
  let P' := P.withAngularCap shape cap positive
  have fits (h : P.Answer) (used : h ∈ S.answers) : ∃ h', P.working h' = (P.working h).withRoom O :=
    rebox h O (served h used).1 (served h used).2.1
  let map (h : P.Answer) : P'.Answer := if used : h ∈ S.answers then (fits h used).choose else h
  have original (h : P.Answer) (used : h ∈ S.answers) : P.working (map h) = (P.working h).withRoom O := by
    rw [show map h = (fits h used).choose from dite_eq_left used]
    exact (fits h used).choose_spec
  have working (h : P.Answer) (used : h ∈ S.answers) :
      P'.working (map h) = scheduledWindowRequest O cap positive (P.working h) := by
    change (P.working (map h)).lowerAngles cap positive = _
    rw [original h used]
    rfl
  let fitted := S.onWindow map O cap positive working (fun h used => ⟨(served h used).2.1, withinAnswers h used⟩)
  have seedWork := working seed S.seed_mem
  have seedJoins := congrArg (fun Q : PacketRequest m n k b => Q.retainedJoins) seedWork
  have seedOrder := congrArg (fun Q : PacketRequest m n k b => Q.taylorOrder) seedWork
  refine ⟨U, O, cap, jets, positive, map seed, fitted.val, sub, fun j => (withinLimit j).trans (low j),
    room, within, background, seedJoins, seedOrder, ?_⟩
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
    change (P'.working (map old)).maximumJoinEpsilon j ≤ limit j
    rw [chosen]
    exact (min_le_right _ _).trans (withinLimit j)

#print axioms FinitePhasePrefix.onWindow
#print axioms FiniteLabelChoices.onWindow
#print axioms FiniteLabelChoices.exists_fittedSchedule

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
