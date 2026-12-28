import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeSelection
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # Selecting common answers over a scheduled context plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {D : PacketData C}
  {S : PreparedListAnswerData V L G} {R : PacketRequest m n k b}

/-- One numerical answer of the announced class pays the entire
context plan, including its words and the same selected joins.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,223–241`. -/
structure ScheduledContextAnswer (S : PreparedListAnswerData V L G) (D : PacketData C)
    (R : PacketRequest m n k b) where
  answer : S.Answer
  working : PacketRequest m n k b
  on : S.On answer univ
  common : ∀ e, (S.working answer).member e = working
  native : PaysFiniteRequest (D.plan R).working working
  joins : working.retainedJoins = R.retainedJoins

/-- Fitting the answer to the native plan keeps its numerical controls.
Source: `04-calculus.tex:34–77,223–241,795–817`. -/
theorem ScheduledContextAnswer.fits (a : ScheduledContextAnswer S D R) :
    (D.plan R).working.Refines (a.working.withItems (D.plan R).working) := by
  obtain ⟨_, retained, _, _, side, angle, _, _, jet, taylor, backstep, small, large, _⟩ := a.native.refines
  exact ⟨Subset.rfl, retained, Subset.rfl, fun _ h => h, side, angle, fun _ h => h, Subset.rfl,
    jet, taylor, backstep, small, large, fun _ h => h⟩

/-- The selected common answer is available to the native member
construction when its list has the same answer data.
Source: `04-calculus.tex:42–77,223–241`. -/
def ScheduledContextAnswer.toCommon {A : PreparedListAnswers V L G}
    (a : ScheduledContextAnswer A.answerData D R) : CommonPreparedAnswer A R :=
  ⟨a.answer, a.working, a.on, a.common, (plannedRequest_pays (D.plan R)).trans a.native, a.joins⟩

/-- Select the whole family of answers using the exact finite class
of the context plan. The class, reserve bound, precision and power are
common at fixed backstep and minimum side weight. A prescribed angle below the
class cap is unchanged at each retained join.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537`. -/
theorem scheduledContextSelection (S : PreparedListAnswerData V L G) (D : PacketData C)
    (family : ScheduledFamilyBounds m)
    (initial : ∀ R, ∃ (cls : ScheduledInitialClass S R) (controls : ScheduledReplyControls V),
      cls.SelectsAt family controls) :
    ∃ select : ∀ R, ScheduledContextAnswer S D R,
      ∀ R : PacketRequest m n k b,
        ∃ (cls : ScheduledInitialClass S (D.plan R).working.unitAngles) (controls : ScheduledReplyControls V),
          cls.SelectsAt family controls ∧
          ∀ Q, (D.plan R).working.SameExceptAngles (D.plan Q).working →
            let a := select Q
            cls.room ⊆ a.working.ordinary.larger ∧
            a.working.jetOrder ≤ cls.orderBound ∧ a.working.taylorOrder ≤ cls.orderBound ∧
            cls.model.SameBeforeCeiling a.working ∧ S.reserve a.answer ≤ cls.reserveBound ∧
            S.RepliesAtControls a.answer univ family controls ∧
            ∀ j ∈ Q.retainedJoins, (D.plan Q).working.maximumJoinEpsilon j ≤ cls.ceiling j →
              a.working.maximumJoinEpsilon j = (D.plan Q).working.maximumJoinEpsilon j := by
  classical
  choose cls controls serve using initial
  let W (R : PacketRequest m n k b) := (D.plan R).working
  let key (R : PacketRequest m n k b) := (W R).unitAngles
  let low (R : PacketRequest m n k b) :=
    (W R).lowerAngles (cls (key R)).ceiling (cls (key R)).ceiling_positive
  have same (R : PacketRequest m n k b) : (key R).SameExceptAngles (low R) :=
    ⟨(show (key R).SameBeforeCeiling (W R) from
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans
      ((W R).sameBeforeCeiling_lowerAngles _ _), rfl, rfl⟩
  have atRequest (R : PacketRequest m n k b) :
      ∃ a : ScheduledContextAnswer S D R,
        (cls (key R)).room ⊆ a.working.ordinary.larger ∧
        a.working.jetOrder ≤ (cls (key R)).orderBound ∧ a.working.taylorOrder ≤ (cls (key R)).orderBound ∧
        (cls (key R)).model.SameBeforeCeiling a.working ∧ S.reserve a.answer ≤ (cls (key R)).reserveBound ∧
        S.RepliesAtControls a.answer univ family (controls (key R)) ∧
        ∀ j ∈ R.retainedJoins, (W R).maximumJoinEpsilon j ≤ (cls (key R)).ceiling j →
          a.working.maximumJoinEpsilon j = (W R).maximumJoinEpsilon j := by
    obtain ⟨a, working, on, common, advance, joins, covered, jet, taylor, model, bounded, reply⟩ :=
      serve (key R) (low R) (same R) (fun j _ => (W R).lowerAngles_below _ _ j)
    have joined : (low R).retainedJoins = R.retainedJoins := D.availability.initial_joins R
    have pay : PaysFiniteRequest (W R) working :=
      ((W R).pays_lowerAngles _ _).trans (pays_of_later advance)
    refine ⟨⟨a, working, on, common, pay, joins.trans joined⟩,
      covered, jet, taylor, model, bounded, reply, fun j held capped => ?_⟩
    have retained : j ∈ (low R).retainedJoins := joined.symm ▸ held
    exact (le_antisymm (advance.1.2.2.2.2.2.1 j) (advance.2.1 j retained)).trans (min_eq_left capped)
  choose select fit jet taylor model bounds reply angles using atRequest
  refine ⟨select, fun R => ⟨cls (key R), controls (key R), serve _, fun Q agrees => ?_⟩⟩
  have eq : key Q = key R := agrees.unitAngles_eq
  change (cls (key R)).room ⊆ _ ∧ _ ≤ (cls (key R)).orderBound ∧ _ ≤ (cls (key R)).orderBound ∧
    (cls (key R)).model.SameBeforeCeiling _ ∧ _ ≤ (cls (key R)).reserveBound ∧
    S.RepliesAtControls _ _ family (controls (key R)) ∧ ∀ j ∈ Q.retainedJoins,
      _ ≤ (cls (key R)).ceiling j → _
  rw [← eq]
  exact ⟨fit Q, jet Q, taylor Q, model Q, bounds Q, reply Q, angles Q⟩

#print axioms ScheduledContextAnswer.fits
#print axioms ScheduledContextAnswer.toCommon
#print axioms scheduledContextSelection

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
