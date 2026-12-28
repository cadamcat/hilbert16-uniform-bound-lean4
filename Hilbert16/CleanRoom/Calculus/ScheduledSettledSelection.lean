import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
/-! # Selection before and after the analytic contour guards

The operand answers keep their original finite inventory. Later
requests carry the extra controls as part of the parent's working
request, so the selected answers preserve the same held angles.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)

def Settlement.original (S : PreparedListAnswerData V L G) (a : S.Answer) : Settlement S :=
  let R := (S.working a).controls
  ⟨a, R.minimumSideWeight, R.maximumJoinEpsilon, R.maximumJoinEpsilon_positive⟩

theorem Settlement.working_original (a : S.Answer) :
    (S.settle shape).working (Settlement.original S a) = S.working a := by
  let R := (S.working a).controls
  have later : LaterRequestExtension R R :=
    ⟨R.refines_refl, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl, fun _ h fresh => (fresh h).elim,
      fun _ h _ => h⟩
  have same := settledControls_eq_of_later (PacketRequest.SameBeforeCeiling.refl R) later rfl
  exact congrArg (fun controls => (⟨controls, (S.working a).items⟩ : ListRequest m n k v b)) same

theorem Settlement.later (A : Settlement S) (e : Fin v) :
    LaterRequestExtension ((S.working A.inner).member e) (((S.settle shape).working A).member e) :=
  settledContour_later ((S.working A.inner).member e) A.side A.cap A.positive

theorem Settlement.fitted (A : Settlement S) {part : Set (Fin v)} {R : ListRequest m n k v b}
    (asked : ∀ e ∈ part, LaterRequestExtension (((S.settle shape).working A).member e) (R.member e))
    {a : S.Answer} (selected : S.FittedLater A.inner part R a) :
    (S.settle shape).FittedLater A part R (Settlement.original S a) := by
  obtain ⟨on, each, joins, fits⟩ := selected
  refine ⟨on, ?_, ?_, ?_⟩
  · rw [Settlement.working_original]
    exact fun e he => ⟨(each e he).1,
      laterExtension_fromSettledContour (side := A.side) (cap := A.cap) (positive := A.positive)
        (each e he).2 ((pays_of_later (asked e he)).trans (each e he).1)⟩
  · rw [Settlement.working_original]
    exact joins
  · rw [Settlement.working_original]
    exact fits

theorem UniformFloors.settle (paid : S.UniformFloors) : (S.settle shape).UniformFloors where
  initial R := by
    obtain ⟨cls, r, pos, select⟩ := paid.initial R
    let first : ScheduledInitialClass (S.settle shape) R :=
      ⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
        cls.model, cls.reserveBound, cls.reserve_nonnegative, by
          intro Q same under
          obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve⟩ := cls.select Q same under
          refine ⟨Settlement.original S a, W, on, ?_, advance, joins, fits, jet, taylor, shaped, reserve⟩
          rw [Settlement.working_original]
          exact common⟩
    refine ⟨first, r, pos, ?_⟩
    intro Q same under
    obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := select Q same under
    refine ⟨Settlement.original S a, W, on, ?_, advance, joins, fits, jet, taylor, shaped, reserve, ?_⟩
    · rw [Settlement.working_original]
      exact common
    · exact fun h => FullFloor.settle shape (Settlement.original S a) (floor h)
  later A part some on R₀ T := by
    obtain ⟨bound, r, pos, select⟩ := paid.later A.inner part some on R₀ T
    refine ⟨bound, r, pos, ?_⟩
    intro R joins items jet taylor advance held entries
    obtain ⟨a, selected, floor, orders⟩ := select R joins items jet taylor
      (fun e he => laterExtension_trans (Settlement.later shape A e) (advance e he))
      (fun e he => by
        have h := held e he
        exact ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩) (fun e he j hj => entries e he j hj)
    exact ⟨Settlement.original S a, Settlement.fitted shape A advance selected,
      FullFloor.settle shape (Settlement.original S a) floor, orders⟩

#print axioms Settlement.fitted
#print axioms UniformFloors.settle

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
