import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Joint list answers for an analytic operation

The old and new occurrences share the working controls, good sweeps
and source floor fixed by the selected operands. A uniform reservation
for the cleanup supplies the additional part of the backstep.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)

local notation "op" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "newAtom" => analyticAtom H rm free
local notation "newGrowth" => analyticListGrowth H op G

theorem analyticGrowth_shape (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (i : Fin w)
    (P Q : PacketRequest m n k b) (same : P.SameGrowthShape Q) :
    extendedGrowth G (analyticListGrowth H op G) (place i) P =
      extendedGrowth G (analyticListGrowth H op G) (place i) Q := by
  cases place i with
  | none => exact analyticListGrowth_shape H op G shape same
  | some e => exact shape e P Q same

open ScheduledAnalyticAnswer

set_option maxHeartbeats 2400000 in
def scheduledAnalyticData :
    PreparedListAnswerData V (fun e => extendedList Y newAtom (place e))
      (fun e => extendedGrowth G newGrowth (place e)) where
  Answer := ScheduledAnalyticAnswer S w
  working := ScheduledAnalyticAnswer.working S
  On := ScheduledAnalyticAnswer.On c₀ input H rm S place
  on_subset A _ _ := ScheduledAnalyticAnswer.on_subset c₀ input H rm S place A
  cuts := ScheduledAnalyticAnswer.cuts c₀ input H rm free S place
  cuts_canonical A e on :=
    preparedAppendCutsAt_canonical c₀ input H rm free S A.inner (A.items e) (place e)
      (single c₀ input H rm S place A e on) (on.2.2 e rfl).1 (on.2.2 e rfl).2.1
  ordinary A e on t here := by
    have read (o) := S.ordinary A.inner _ (single c₀ input H rm S place A e on o) t here
    cases h : place e with
    | none =>
      have frame := read none
      rw [h] at frame
      change t ∈ (Y c₀).core.ordinaryDomain at frame
      exact ordinary (isContext ▸ frame)
    | some x =>
      have old := read none
      rw [h] at old
      exact old
  fits A e on :=
    preparedAppendFitsAt c₀ input H rm free S A.inner (A.items e) (place e)
      (single c₀ input H rm S place A e on) (on.2.2 e rfl).1 (on.2.2 e rfl).2.1
  good A := S.good A.inner
  reserve := ScheduledAnalyticAnswer.reserve S
  reserve_nonnegative := ScheduledAnalyticAnswer.reserve_nonnegative S
  reply A _ index on _ reference angular carried seed lifts δ hδ := by
    obtain ⟨J, _, read⟩ := ScheduledAnalyticAnswer.reply c₀ input H rm free S place A
      isContext isInput marks backgrounds positive index on reference angular carried seed lifts δ hδ
    exact ListReplyWithin.full (width := (S.working A.inner).controls.safeIntervalLength / 3)
      ⟨J, read⟩ (by
        change (S.working A.inner).controls.safeIntervalLength / 3 ≤ (S.working A.inner).controls.safeIntervalLength
        linarith [(S.working A.inner).controls.safeIntervalLength_positive])

local notation "dataAt" => scheduledAnalyticData c₀ input H rm free S place
  isContext isInput ordinary marks backgrounds positive

theorem scheduledAnalyticData_short (short : S.ShortWindows) : (dataAt).ShortWindows where
  fits A := short.fits A.inner
  orders A := short.orders A.inner
  reply A _ index on _ reference angular carried seed lifts δ hδ := by
    obtain ⟨J, _, read⟩ := ScheduledAnalyticAnswer.reply c₀ input H rm free S place A
      isContext isInput marks backgrounds positive index on reference angular carried seed lifts δ hδ
    exact ⟨J, read⟩

theorem scheduledAnalyticData_floor (A : ScheduledAnalyticAnswer S w) (P : Set (Fin w)) :
    (dataAt).FullFloor A P (min A.floor 1 / 2) (half_pos (lt_min A.positive one_pos)) := by
  intro _ u index on _ ι reference _ angular carried
  exact ScheduledAnalyticAnswer.reply c₀ input H rm free S place A isContext isInput marks backgrounds positive
    index on reference angular carried

#print axioms analyticGrowth_shape
#print axioms scheduledAnalyticData
#print axioms scheduledAnalyticData_short
#print axioms scheduledAnalyticData_floor

end Hilbert16.CleanRoom.PositiveAnalytic
