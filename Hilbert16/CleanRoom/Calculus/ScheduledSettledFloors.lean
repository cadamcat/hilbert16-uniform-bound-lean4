import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAdmissionFloor
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The common floor after settling the free angles

The old answer is chosen before imposing the extra angular controls.
The new guard can raise the side weight and decrease the free angles.
It leaves the retained angles, backstep and ordinary box fixed.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint
open private originalContourSeed settledContourOwn from Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswerData V L G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)

structure Settlement (S : PreparedListAnswerData V L G) where
  inner : S.Answer
  side : ℝ
  cap : Fin m → ℝ
  positive : ∀ j, 0 < cap j

def settle : PreparedListAnswerData V L G where
  Answer := Settlement S
  working A := settledListRequest (S.working A.inner) A.side A.cap A.positive
  On A := S.On A.inner
  on_subset A := S.on_subset A.inner
  cuts A e on := settledContourCuts (side := A.side) (positive := A.positive) (S.cuts A.inner e on)
  cuts_canonical A e on t ht := S.cuts_canonical A.inner e on t ht
  ordinary A e on := S.ordinary A.inner e on
  fits A e on := S.fits A.inner e on
  good A := S.good A.inner
  reserve A := S.reserve A.inner
  reserve_nonnegative A := S.reserve_nonnegative A.inner
  reply A _ index on _ reference rooms carried seed lifts δ hδ := by
    let W := (S.working A.inner).select index
    exact listReply_atSettledContour_fromAdmission (side := A.side) (cap := A.cap) (positive := A.positive)
      V W (fun e => L (index e)) (fun e => G (index e)) (fun e => shape (index e))
      (fun e => S.cuts A.inner (index e)
        (S.on_subset A.inner _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
      (fun _ => (S.good A.inner).sets δ) (le_add_of_nonneg_right (S.reserve_nonnegative A.inner))
      (fun old angular carries flags agrees => S.reply A.inner index on _ old angular carries flags agrees δ hδ)
      reference rooms carried seed lifts

variable {S}

theorem ShortWindows.settle (short : S.ShortWindows) : (S.settle shape).ShortWindows where
  fits A := short.fits A.inner
  orders A := short.orders A.inner
  reply A _ index on _ reference rooms carried seed lifts δ hδ := by
    let W := (S.working A.inner).select index
    exact listReplyWithin_atSettledContour_fromAdmission
      (side := A.side) (cap := A.cap) (positive := A.positive)
      V W (fun e => L (index e)) (fun e => G (index e)) (fun e => shape (index e))
      (fun e => S.cuts A.inner (index e)
        (S.on_subset A.inner _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
      (fun _ => (S.good A.inner).sets δ) (le_add_of_nonneg_right (S.reserve_nonnegative A.inner))
      (fun old angular carries flags agrees => short.reply A.inner index on _ old angular carries flags agrees δ hδ)
      reference rooms carried seed lifts

theorem FullFloor.settle (A : Settlement S) {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor A.inner part r pos) :
    (S.settle shape).FullFloor A part r pos := by
  intro _ u index on active ι reference _ rooms carried read seed lifts δ hδ
  let W := (S.working A.inner).select index
  let R := replyReferenceRequest W.controls (S.reserve A.inner) (S.reserve_nonnegative A.inner)
  let old := originalContourFamily (R := R) (side := A.side) (positive := A.positive) reference
  have oldRooms : old.InAngularRooms := by
    obtain ⟨p, weight, h⟩ := rooms
    exact ⟨p, (le_max_left _ _).trans weight, h⟩
  have oldCarried : V.carrier.Carries old :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨family, within⟩ := ScheduledFamilyBounds.exists_contains oldRooms oldCarried.taylor
  obtain ⟨J, lower, reply⟩ :=
    paid family index on active ι old within oldRooms oldCarried
      (fun e i => originalContourSeed (R := W.member e) (side := A.side) (positive := A.positive)
        (T := (read.withItems (W.items e)).test i) (seed e i)) lifts δ hδ
  exact ⟨settledContourOwn (W := W) (side := A.side) (positive := A.positive) (A := read) J, lower,
    listReplyWithinAt_atSettledContour (side := A.side) (positive := A.positive) W read
      (fun e => S.cuts A.inner (index e)
        (S.on_subset A.inner _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
      seed (fun e => G (index e)) (fun e => shape (index e)) (fun _ => (S.good A.inner).sets δ) reply⟩

#print axioms settle
#print axioms ShortWindows.settle
#print axioms FullFloor.settle

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
