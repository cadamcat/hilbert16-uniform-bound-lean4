import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularFiniteWindowFit
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The common window of a scheduled calculation

One finite set contains the seed, its root, the main continuation
at each preceding band, all its earlier siblings, and the final
label donor. Their largest order determines the common window.
Source: 03-separation.tex:91–112,142–147,191–205,1053–1115;
04-calculus.tex:34–77,199–241,504–537,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ} {P : PreparedScalarAnswers carrier Out growth}
  {seed parent : P.Answer} {ell : Space m} {p : Fin m}

/-- The prepared answers at the earlier siblings of one selected step. -/
def PreparedFinitePrefixSchedule.siblingAnswers {p : Fin m} {parent : P.Answer} {ell : Space m}
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)) :
    Finset P.Answer := by
  classical
  exact ((earlierChildSet_finite Out p ell (ell p)).toFinset.attach).image (fun key =>
    (earlier key.val ((Set.Finite.mem_toFinset _).mp key.property)).answer)

/-- Every working cut used in the scheduled prefix, including its seed. -/
def PreparedFinitePrefixSchedule.answers : ∀ {j : Fin m} {a : P.Answer},
    PreparedFinitePrefixSchedule P seed ell j a → Finset P.Answer
  | _, _, .first root => by
      classical
      exact {seed, root.answer}
  | _, _, .advance _ prefixSchedule earlier along => by
      classical
      exact insert along.answer (prefixSchedule.answers ∪ siblingAnswers earlier)

/-- The selected sibling is among the finite answers. -/
theorem PreparedFinitePrefixSchedule.sibling_mem (p : Fin m) (parent : P.Answer) (ell : Space m)
    (earlier : ∀ c ∈ earlierChildSet Out p ell (ell p),
      PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos))
    {a : ℝ} (member : a ∈ earlierChildSet Out p ell (ell p)) :
    (earlier a member).answer ∈ siblingAnswers earlier := by
  classical
  apply Finset.mem_image.mpr
  let key : (earlierChildSet_finite Out p ell (ell p)).toFinset :=
    ⟨a, (Set.Finite.mem_toFinset _).mpr member⟩
  exact ⟨key, Finset.mem_attach _ _, rfl⟩

theorem PreparedFinitePrefixSchedule.seed_mem (S : PreparedFinitePrefixSchedule P seed ell p parent) :
    seed ∈ S.answers := by
  classical
  induction S with
  | first root => simp [PreparedFinitePrefixSchedule.answers]
  | advance hp previous siblings along ih =>
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ih)))

/-- A negative label uses its prefix schedule and the final finite sweep
through the earlier children. -/
structure PreparedNegativeLabelSchedule (P : PreparedScalarAnswers carrier Out growth)
    (seed : P.Answer) (ell : Space m) (p : Fin m) (a : ℝ) where
  parent : P.Answer
  prefixSchedule : PreparedFinitePrefixSchedule P seed ell p parent
  earlier : ∀ c ∈ earlierChildSet Out p ell a,
    PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell c 1 one_pos)
  donor : PreparedPhaseSelection P parent (childRequestAt Out (P.working parent) p ell a 1 one_pos)

namespace PreparedNegativeLabelSchedule

variable {a : ℝ}

/-- The full finite catalog also includes the siblings at the final
label, where no main exponent is advanced. -/
def answers (S : PreparedNegativeLabelSchedule P seed ell p a) : Finset P.Answer := by
  classical
  exact insert S.donor.answer (S.prefixSchedule.answers ∪
    (earlierChildSet_finite Out p ell a).toFinset.attach.image
      (fun child => (S.earlier child.val ((Set.Finite.mem_toFinset _).mp child.property)).answer))

theorem prefix_mem (S : PreparedNegativeLabelSchedule P seed ell p a) {h : P.Answer}
    (used : h ∈ S.prefixSchedule.answers) : h ∈ S.answers := by
  classical
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl used)))

theorem earlier_mem (S : PreparedNegativeLabelSchedule P seed ell p a) {c : ℝ}
    (used : c ∈ earlierChildSet Out p ell a) : (S.earlier c used).answer ∈ S.answers := by
  classical
  apply Finset.mem_insert.mpr
  refine Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ?_)))
  let child : (earlierChildSet_finite Out p ell a).toFinset := ⟨c, (Set.Finite.mem_toFinset _).mpr used⟩
  exact ⟨child, Finset.mem_attach _ _, rfl⟩

theorem donor_mem (S : PreparedNegativeLabelSchedule P seed ell p a) : S.donor.answer ∈ S.answers := by
  classical
  exact Finset.mem_insert_self _ _

theorem seed_mem (S : PreparedNegativeLabelSchedule P seed ell p a) : seed ∈ S.answers :=
  S.prefix_mem S.prefixSchedule.seed_mem

/-- Choose one window neighbourhood, one ordinary room and one angle
cap for the entire label calculation. -/
theorem exists_windowFit (S : PreparedNegativeLabelSchedule P seed ell p a)
    {K : PacketCore Tag F n b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {depth : RayDepth K}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood K U ∧ WindowBackgroundsIn K U order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood K U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith K mark order power U depth jets Q) :
    ∃ (U : Set (ComplexSpace n)) (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood K U ∧ O.larger ⊆ U ∧ (∀ j, 0 < cap j) ∧ WindowBackgroundsIn K U order ∧
      ∀ h ∈ S.answers,
        O.smaller ⊆ (P.working h).ordinary.smaller ∧ O.larger ⊆ (P.working h).ordinary.larger ∧
        ∀ Q : PacketRequest m n k b, Q.jetOrder = (P.admission h).jetOrder →
          Q.taylorOrder = (P.admission h).taylorOrder → (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark order power U depth jets Q := by
  classical
  let used := S.answers
  obtain ⟨U, cap, jets, room, positive, bounds, read⟩ :=
    exists_windowFit_of_finiteAdmissions (fun h : used => P.admission h.val) backgrounds windows
  let neighbourhood := U ∩ ⋂ h : used, (P.working h.val).ordinary.smaller
  have opened : IsOpen neighbourhood :=
    room.opened.inter (isOpen_iInter_of_finite fun h => (P.working h.val).ordinary.smaller_open)
  have centre : complexify b ∈ neighbourhood :=
    ⟨room.contains, mem_iInter.mpr fun h => (P.working h.val).ordinary.contains_germ⟩
  obtain ⟨O, _, fit, _⟩ := (P.working seed).ordinary.bounded_refinement_within neighbourhood opened centre
  refine ⟨U, O, cap, jets, room, fit.trans inter_subset_left, positive, bounds, fun h selected => ?_⟩
  let i : used := ⟨h, selected⟩
  have small : O.larger ⊆ (P.working h).ordinary.smaller :=
    fit.trans (inter_subset_right.trans (iInter_subset (fun j : used => (P.working j.val).ordinary.smaller) i))
  have own : O.smaller ⊆ O.larger := fun _ z => O.closure_inside (subset_closure z)
  exact ⟨own.trans small, small.trans fun _ z => (P.working h).ordinary.closure_inside (subset_closure z), read i⟩

end PreparedNegativeLabelSchedule

set_option maxHeartbeats 6500000 in
/-- Select all the answers through the final donor, before the family
and the numerical contour choices. -/
theorem PreparedScalarAnswers.exists_negativeLabelSchedule (seed : P.Answer) (ν : Retest.FlagExponent m)
    (fits : ChainRootFitsAt Out (P.working seed) ν) (joinless : (P.working seed).retainedJoins = ∅)
    (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (member : a ∈ earlierChildSet Out p (exponentCoordinates m ν) (exponentCoordinates m ν p)) :
    Nonempty (PreparedNegativeLabelSchedule P seed (exponentCoordinates m ν) p a) := by
  let ell := exponentCoordinates m ν
  obtain ⟨parent, joins, room, ⟨prefixSchedule⟩⟩ := P.exists_finitePrefixSchedule seed ν fits joinless p
  let R := P.working parent
  have previous (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have chooseAt (c : ℝ) (used : c ∈ earlierChildSet Out p ell (ell p)) :
      Nonempty (PreparedPhaseSelection P parent (childRequestAt Out R p ell c 1 one_pos)) := by
    let ask := childRequestAt Out R p ell c 1 one_pos
    have same : R.withRoom ask.ordinary = R := by
      change R.withRoom R.ordinary = R
      cases R
      rfl
    apply P.exists_phaseSelection parent ask (childRequestAt_extension R p ell previous c 1 one_pos)
    rw [same]
    exact (fits.2 p hp R (by rw [room]) c (Or.inr used) 1 one_pos).1
  obtain ⟨donor⟩ := chooseAt a member
  refine ⟨⟨parent, prefixSchedule, fun c used => Classical.choice (chooseAt c ?_), donor⟩⟩
  exact ⟨used.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp used.2).trans (Set.mem_Iio.mp member.2))⟩

/-- The selected prefix and one final label donor share a room and cap,
even when the chart's window service is indexed by the order bound. -/
theorem PreparedFinitePrefixSchedule.exists_windowFit
    (schedule : PreparedFinitePrefixSchedule P seed ell p parent) (donor : P.Answer)
    {K : PacketCore Tag F n b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {depth : RayDepth K}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood K U ∧ WindowBackgroundsIn K U order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood K U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith K mark order power U depth jets Q) :
    ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood K U ∧ (∀ j, 0 < ceiling j) ∧ WindowBackgroundsIn K U order ∧
      ∀ a : P.Answer, a = donor ∨ a ∈ schedule.answers →
        ∀ Q : PacketRequest m n k b, Q.jetOrder = (P.admission a).jetOrder →
          Q.taylorOrder = (P.admission a).taylorOrder →
          (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
          WindowServesRoomsWith K mark order power U depth jets Q := by
  classical
  let used := insert donor schedule.answers
  obtain ⟨U, cap, jets, room, positive, bounds, read⟩ :=
    exists_windowFit_of_finiteAdmissions (fun a : used => P.admission a.val) backgrounds windows
  exact ⟨U, cap, jets, room, positive, bounds, fun a ha => read ⟨a, Finset.mem_insert.mpr ha⟩⟩

/-- The selected working cuts can all use one smaller ordinary room
inside the common window neighbourhood. -/
theorem PreparedFinitePrefixSchedule.exists_roomInWindow
    (schedule : PreparedFinitePrefixSchedule P seed ell p parent) (donor : P.Answer)
    {U : Set (ComplexSpace n)} (opened : IsOpen U) (contains : complexify b ∈ U) :
    ∃ O : OrdinaryRoom n b, O.larger ⊆ U ∧
      ∀ a : P.Answer, a = donor ∨ a ∈ schedule.answers →
        O.smaller ⊆ (P.working a).ordinary.smaller ∧ O.larger ⊆ (P.working a).ordinary.larger := by
  classical
  let used := insert donor schedule.answers
  let neighbourhood := U ∩ ⋂ a : used, (P.working a.val).ordinary.smaller
  have openNeighbourhood : IsOpen neighbourhood :=
    opened.inter (isOpen_iInter_of_finite fun a => (P.working a.val).ordinary.smaller_open)
  have centre : complexify b ∈ neighbourhood :=
    ⟨contains, mem_iInter.mpr fun a => (P.working a.val).ordinary.contains_germ⟩
  obtain ⟨O, _, fit, _⟩ :=
    (P.working seed).ordinary.bounded_refinement_within neighbourhood openNeighbourhood centre
  refine ⟨O, fit.trans inter_subset_left, fun a member => ?_⟩
  let i : used := ⟨a, Finset.mem_insert.mpr member⟩
  have small : O.larger ⊆ (P.working a).ordinary.smaller :=
    fit.trans (inter_subset_right.trans (iInter_subset (fun j : used => (P.working j.val).ordinary.smaller) i))
  have own : O.smaller ⊆ O.larger := fun _ z => O.closure_inside (subset_closure z)
  exact ⟨own.trans small, small.trans fun _ z => (P.working a).ordinary.closure_inside (subset_closure z)⟩

#print axioms PreparedFinitePrefixSchedule.sibling_mem
#print axioms PreparedNegativeLabelSchedule.prefix_mem
#print axioms PreparedNegativeLabelSchedule.earlier_mem
#print axioms PreparedNegativeLabelSchedule.donor_mem
#print axioms PreparedNegativeLabelSchedule.seed_mem
#print axioms PreparedNegativeLabelSchedule.exists_windowFit
#print axioms PreparedScalarAnswers.exists_negativeLabelSchedule
#print axioms PreparedFinitePrefixSchedule.exists_windowFit
#print axioms PreparedFinitePrefixSchedule.exists_roomInWindow

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
