import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
/-! # The constant floor and the scheduled chart record -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListAnswers

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open LaterWordsDraft ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  (S : ListAnswers V Y G)

/-- At the constant context all finite classes can take the same
source floor. The constant answer keeps both requested orders.
Source: `04-calculus.tex:34–77,141–158,223–241`. -/
theorem measured_of_uniform {floor : ℝ} (positive : 0 < floor)
    (paid : ∀ a, S.ShortSourceFloor a floor)
    (exactOrders : ∀ a (part : Set (Fin v)) (R : ListRequest m n k v b), part.Nonempty → S.On a part →
      (∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e)) →
      ∃ next, S.MeasuredLaterSelection a part R next ∧
        (S.working next).controls.jetOrder = R.controls.jetOrder ∧
        (S.working next).controls.taylorOrder = R.controls.taylorOrder) :
    S.MeasuredInitial ∧ S.MeasuredLater := by
  constructor
  · intro R
    obtain ⟨ceiling, low, classes⟩ := S.initial R
    obtain ⟨room, opened, centre, bound, model, serve⟩ := classes R (PacketRequest.SameItems.refl R)
    refine ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped⟩ := serve Q same below
    exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, paid a⟩
  · intro a part some on R₀ T
    refine ⟨T, floor, positive, ?_⟩
    intro R _ _ jet taylor advance
    obtain ⟨next, selected, hjet, htaylor⟩ := exactOrders a part R some on advance
    exact ⟨next, selected, paid next, hjet.le.trans jet, htaylor.le.trans taylor⟩

end Hilbert16.CleanRoom.JointGrowth.ListAnswers
