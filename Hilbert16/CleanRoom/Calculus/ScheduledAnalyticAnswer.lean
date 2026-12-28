import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledAdmissionFloor
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The short-window reply for an analytic occurrence

For a selected part of the list retain the old joint estimate on
the actual operands, with its source precision. Only occurrences of
the new output need the extra admission for the zero-prefix window
and the cleaned transitions.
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

local notation "op" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "newAtom" => analyticAtom H rm free
local notation "newGrowth" => analyticListGrowth H op G
local notation "listAt" => (fun e => extendedList Y newAtom (place e))

structure ScheduledAnalyticAnswer (S : PreparedListAnswerData V Y G) (w : ℕ) where
  inner : S.Answer
  items : Fin w → PacketRequest m n k b
  analyticReserve : ℝ
  analyticReserve_nonnegative : 0 ≤ analyticReserve
  floor : ℝ
  positive : 0 < floor

namespace ScheduledAnalyticAnswer

variable (A : ScheduledAnalyticAnswer S w)

def working : ListRequest m n k w b := ⟨(S.working A.inner).controls, A.items⟩

def reserve : ℝ := max 1 (max (S.reserve A.inner) A.analyticReserve)

theorem reserve_nonnegative : 0 ≤ A.reserve S := zero_le_one.trans (le_max_left _ _)

def On (P : Set (Fin w)) : Prop :=
  S.On A.inner (appendReads c₀ input place P) ∧
  S.FullFloor A.inner (appendReads c₀ input place P) A.floor A.positive ∧
  ∀ e ∈ P, appendOccurrencePaidAt c₀ input H (S.working A.inner) (A.items e) (place e) ∧
    appendOccurrenceFittedAt H rm S A.inner (place e) (A.items e) ∧
    (place e = none → PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
      (S.working A.inner).controls (A.items e) A.analyticReserve A.analyticReserve_nonnegative)

theorem on_subset {P P' : Set (Fin w)} (sub : P' ⊆ P)
    (on : On c₀ input H rm S place A P) : On c₀ input H rm S place A P' := by
  have reads : appendReads c₀ input place P' ⊆ appendReads c₀ input place P := by
    rintro x ⟨e, he, o, h⟩
    exact ⟨e, sub he, o, h⟩
  exact ⟨S.on_subset A.inner _ _ reads on.1, on.2.1.mono reads, fun e he => on.2.2 e (sub he)⟩

theorem single (e : Fin w) (on : On c₀ input H rm S place A {e}) (o : Option (Fin s)) :
    S.On A.inner {appendOperand c₀ input (place e) o} :=
  S.on_subset A.inner _ _ (singleton_subset_iff.mpr
    (show appendOperand c₀ input (place e) o ∈ appendReads c₀ input place {e} from ⟨e, rfl, o, rfl⟩)) on.1

def cuts (e : Fin w) (on : On c₀ input H rm S place A {e}) :
    WorkingCuts (listAt e).core ((working S A).member e) :=
  preparedAppendCutsAt c₀ input H rm free S A.inner (A.items e) (place e)
    (single c₀ input H rm S place A e on) (on.2.2 e rfl).1 (on.2.2 e rfl).2.1

variable (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positiveInputs : ∀ e, (T.core e).tree.array.IsPositive)

set_option maxHeartbeats 2400000 in
include isContext isInput marks backgrounds positiveInputs in
theorem reply {u : ℕ} (index : Fin (u + 1) → Fin w)
    (on : On c₀ input H rm S place A (range index)) {ι : Type}
    (reference : ControlledPacketTests F b
      (replyReferenceRequest (working S A).controls (reserve S A) (reserve_nonnegative S A)) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let read := reference.weaken (refines_replyReference (working S A).controls (reserve_nonnegative S A)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (listAt (index e)).core ((read.withItems (A.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ∃ J : OwnEstimates ((working S A).select index) read (fun e => listAt (index e)),
        (∀ e, min A.floor 1 / 2 ≤ (J.bounds e).sourcePrecision) ∧
        ListReplyWithinAt ((working S A).select index) read (fun e => listAt (index e))
          (fun e => cuts c₀ input H rm free S place A (index e)
            (on_subset c₀ input H rm S place A (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => extendedGrowth G newGrowth (place (index e))) (fun _ => (S.good A.inner).sets δ)
          ((working S A).controls.safeIntervalLength / 3) J := by
  intro read seed lifts δ hδ
  have atOne e := on.2.2 (index e) (mem_range_self e)
  have active : {x | ∃ e o, appendOperand c₀ input (place (index e)) o = x} ⊆
      appendReads c₀ input place (range index) := by
    rintro x ⟨e, o, h⟩
    exact ⟨index e, mem_range_self e, o, h⟩
  have used := S.on_subset A.inner _ _ active on.1
  have oldReserve : S.reserve A.inner ≤ reserve S A := (le_max_left _ _).trans (le_max_right _ _)
  have analyticReserve : A.analyticReserve ≤ reserve S A := (le_max_right _ _).trans (le_max_right _ _)
  exact appendReplyWithinFromAdmissionAt_withFloor c₀ input H rm free (S.working A.inner)
    (S.on_subset A.inner) (S.cuts A.inner) (S.cuts_canonical A.inner) (fun x hx => (S.fits A.inner x hx).1)
    isContext isInput marks backgrounds positiveInputs
    (fun e => place (index e)) (fun e => A.items (index e)) (fun e => (atOne e).1) used
    (reserve_nonnegative S A) A.analyticReserve_nonnegative analyticReserve (fun e => (atOne e).2.2)
    reference angular carried (S.good A.inner).sets (width := (working S A).controls.safeIntervalLength / 3)
    A.floor (fun idx live sub admitted rooms carriage =>
      on.2.1.reply_at_larger_reserve idx live (sub.trans active) (reserve_nonnegative S A)
        oldReserve admitted rooms carriage)
    seed lifts _
    (fun e => preparedAppendCutsAt_chosen c₀ input H rm free S A.inner (A.items (index e)) (place (index e))
      (single c₀ input H rm S place A (index e)
        (on_subset c₀ input H rm S place A (singleton_subset_iff.mpr (mem_range_self e)) on))
      (atOne e).1 (atOne e).2.1) δ hδ

#print axioms on_subset
#print axioms cuts
#print axioms reply

end ScheduledAnalyticAnswer

end Hilbert16.CleanRoom.PositiveAnalytic
