import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Restricting the selected answers by a condition on each active request

The working list, canonical cuts and precision estimates are unchanged.
Only active occurrences must supply the additional condition.
Source: `04-calculus.tex:34–77,223–241,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswerData V L G)
  (condition : Fin v → PacketRequest m n k b → Prop)

def guarded (guard : Fin v → S.Answer → Prop) : PreparedListAnswerData V L G where
  Answer := S.Answer
  working := S.working
  On a P := S.On a P ∧ ∀ e ∈ P, guard e a
  on_subset a P Q sub on := ⟨S.on_subset a P Q sub on.1, fun e he => on.2 e (sub he)⟩
  cuts a e on := S.cuts a e on.1
  cuts_canonical a e on := S.cuts_canonical a e on.1
  ordinary a e on := S.ordinary a e on.1
  fits a e on := S.fits a e on.1
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a _ index on := S.reply a index on.1

def tracked : PreparedListAnswerData V L G :=
  S.guarded fun e a => condition e ((S.working a).member e)

variable {S} (guard : Fin v → S.Answer → Prop)

theorem ShortWindows.guarded (short : S.ShortWindows) : (S.guarded guard).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on := short.reply a index on.1

theorem FullFloor.guarded {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos) : (S.guarded guard).FullFloor a part r pos :=
  fun family _ index on => paid family index on.1

theorem FittedLater.guarded {a next : S.Answer} {part : Set (Fin v)} {R : ListRequest m n k v b}
    (paid : S.FittedLater a part R next)
    (ok : ∀ e ∈ part, guard e next) :
    (S.guarded guard).FittedLater a part R next :=
  ⟨⟨paid.1, ok⟩, paid.2⟩

theorem initial_guarded {R : PacketRequest m n k b}
    (cls : ScheduledInitialClass S R) {r : ℝ} {pos : 0 < r}
    (select : cls.SelectsWhen False (fun a => S.FullFloor a univ r pos ∧ ∀ e, guard e a)) :
    ∃ main : ScheduledInitialClass (S.guarded guard) R,
      main.SelectsWhen False (fun a => (S.guarded guard).FullFloor a univ r pos) := by
  let main : ScheduledInitialClass (S.guarded guard) R :=
    ⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, by
        intro Q same under
        obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, ok⟩ :=
          select Q same under
        exact ⟨a, W, ⟨on, fun e _ => (ok False.elim).2 e⟩, common, advance, joins, wide, jet, taylor,
          fixed, reserve⟩⟩
  refine ⟨main, fun Q same under => ?_⟩
  obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, ok⟩ := select Q same under
  obtain ⟨paid, recorded⟩ := ok False.elim
  exact ⟨a, W, ⟨on, fun e _ => recorded e⟩, common, advance, joins, wide, jet, taylor, fixed,
    reserve, fun _ => paid.guarded guard⟩

#print axioms ShortWindows.guarded
#print axioms FullFloor.guarded
#print axioms FittedLater.guarded
#print axioms initial_guarded

theorem ShortWindows.tracked (short : S.ShortWindows) : (S.tracked condition).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on := short.reply a index on.1

theorem FullFloor.tracked {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos) : (S.tracked condition).FullFloor a part r pos :=
  fun family _ index on => paid family index on.1

theorem FittedLater.tracked {a next : S.Answer} {part : Set (Fin v)} {R : ListRequest m n k v b}
    (paid : S.FittedLater a part R next)
    (ok : ∀ e ∈ part, condition e ((S.working next).member e)) :
    (S.tracked condition).FittedLater a part R next :=
  ⟨⟨paid.1, ok⟩, paid.2⟩

#print axioms ShortWindows.tracked
#print axioms FullFloor.tracked
#print axioms FittedLater.tracked

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
