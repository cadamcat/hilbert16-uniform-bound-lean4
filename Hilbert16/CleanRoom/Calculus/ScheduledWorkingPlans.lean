import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
/-! # The common working class and reserve of the selected member plans

The bounds on the preparation concern the working shapes and the
lengths of the earlier readings. They are independent of any lower
bound on the numerical source precision of a response.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {ctx : PacketData C}
  {S : PreparedListAnswerData V L G}

/-- Before fitting the native ordinary room, the common selected
working requests have stable finite shapes and bounded total reserves. -/
def SelectedPlanBounds (working : PacketRequest m n k b → PacketRequest m n k b)
    (reserve : PacketRequest m n k b → ℝ) : Prop :=
  ∀ R, ∃ (limit : ℝ) (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∀ Q, R.SameBeforeCeiling Q →
    (working R).SameBeforeCeiling (working Q) ∧ reserve Q ≤ max limit 0 ∧
    ∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cap j → (working Q).maximumJoinEpsilon j = Q.maximumJoinEpsilon j

/-- Reserve a safe column on an interval of length at most one
before choosing the family. Source: `03-separation.tex:149–172,435–499`. -/
def shortColumnRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    safeIntervalLength := min R.safeIntervalLength 1
    safeIntervalLength_positive := lt_min R.safeIntervalLength_positive one_pos }

theorem pays_shortColumnRequest (R : PacketRequest m n k b) :
    PaysFiniteRequest R (shortColumnRequest R) :=
  ⟨R.refines_refl, fun _ h => h, min_le_left _ _, le_rfl⟩

theorem shortColumn_same {R Q : PacketRequest m n k b} (same : R.SameBeforeCeiling Q) :
    (shortColumnRequest R).SameBeforeCeiling (shortColumnRequest Q) :=
  ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions, same.normalizations,
    same.jetOrder, same.taylorOrder, same.angularBufferPowers, congrArg (min · 1) same.safeIntervalLength,
    same.collarWindowConstant, same.ordinary, same.ordinaryDomainRequirements⟩

theorem selectScheduledPlans (ctx : PacketData C) (classes : ScheduledPlanClasses ctx)
    (S : PreparedListAnswerData V L G) (initial : ∀ R, Nonempty (ScheduledInitialClass S R)) :
    ∃ select : ∀ R, ScheduledContextAnswer S ctx R,
      (∀ R, (select R).working.safeIntervalLength ≤ 1) ∧
      SelectedPlanBounds (fun R => (select R).working) (fun R => S.reserve (select R).answer + ctx.familyReserve R) := by
  classical
  let cls R := Classical.choice (initial R)
  let W (R : PacketRequest m n k b) := shortColumnRequest (ctx.plan R).working
  let group R := cls (W R).unitControls
  let low R := (W R).lowerAngles (group R).ceiling (group R).ceiling_positive
  have pick (R) : ∃ a : ScheduledContextAnswer S ctx R,
      a.working.safeIntervalLength ≤ 1 ∧ (group R).model.SameBeforeCeiling a.working ∧ S.reserve a.answer ≤ (group R).reserveBound ∧
      ∀ j ∈ R.retainedJoins, (W R).maximumJoinEpsilon j ≤ (group R).ceiling j →
        a.working.maximumJoinEpsilon j = (W R).maximumJoinEpsilon j := by
    have same : (W R).unitControls.SameBeforeCeiling (low R) :=
      (show (W R).unitControls.SameBeforeCeiling (W R) from
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans
          ((W R).sameBeforeCeiling_lowerAngles _ _)
    obtain ⟨a, working, on, common, advance, joins, _, _, _, model, bounded⟩ :=
      (group R).select (low R) same (fun j _ => (W R).lowerAngles_below _ _ j)
    have joined : (low R).retainedJoins = R.retainedJoins := ctx.availability.initial_joins R
    have paid : PaysFiniteRequest (W R) working := ((W R).pays_lowerAngles _ _).trans (pays_of_later advance)
    refine ⟨⟨a, working, on, common, (pays_shortColumnRequest _).trans paid,
      joins.trans joined⟩, paid.safe.trans (min_le_right _ _), model, bounded, fun j held capped => ?_⟩
    exact (le_antisymm (advance.1.2.2.2.2.2.1 j) (advance.2.1 j (joined.symm ▸ held))).trans (min_eq_left capped)
  choose select short model reserve angles using pick
  refine ⟨select, short, fun R => ?_⟩
  obtain ⟨limit, cap, pos, stable⟩ := classes R
  refine ⟨(group R).reserveBound + max limit 0, fun j => min (cap j) ((group R).ceiling j),
    fun j => lt_min (pos j) ((group R).ceiling_positive j), fun Q same => ?_⟩
  obtain ⟨sameW, bound, exactAngle⟩ := stable Q same
  have groupEq : HEq (group Q) (group R) := by
    unfold group
    rw [show (W Q).unitControls = (W R).unitControls from (shortColumn_same sameW).unitControls_eq]
  have changeClass {R Q : PacketRequest m n k b}
      {X : ScheduledInitialClass S Q} {Y : ScheduledInitialClass S R} (e : Q = R) (h : HEq X Y) :
      X.model = Y.model ∧ X.reserveBound = Y.reserveBound ∧ X.ceiling = Y.ceiling := by
    subst Q
    cases eq_of_heq h
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨eqModel, eqReserve, eqCeiling⟩ := changeClass (shortColumn_same sameW).unitControls_eq groupEq
  refine ⟨(model R).symm.trans (eqModel ▸ model Q), ?_, fun j held below => ?_⟩
  · exact (add_le_add ((reserve Q).trans_eq eqReserve) bound).trans (le_max_left _ _)
  · have eq := exactAngle j held (below.trans (min_le_left _ _))
    exact (angles Q j held (eq.trans_le ((below.trans (min_le_right _ _)).trans_eq (congrFun eqCeiling j).symm))).trans eq

#print axioms selectScheduledPlans

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
