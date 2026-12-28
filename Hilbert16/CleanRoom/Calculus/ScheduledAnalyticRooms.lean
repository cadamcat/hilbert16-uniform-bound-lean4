import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticInitial
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReplyDemandParts
import Hilbert16.Retest.FormalArray
/-! # The ordinary box for a later analytic reading

When the caller fits, the old coefficient domains together with the
new ones cover the closed analytic demand there. Otherwise take a
smaller box for the union of the newly requested domains. This is
done before asking the operands for their actual answer.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,141–158,245–306,417–429`. -/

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

local notation "newAtom" => analyticAtom H rm free

def AnalyticCallerFits (A : ScheduledAnalyticAnswer S w) (P : Set (Fin w))
    (R : ListRequest m n k w b) : Prop :=
  ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
    (((A.working S).member e).withRoom R.controls.ordinary) (R.member e)

theorem scheduledAnalyticBox (A : ScheduledAnalyticAnswer S w) (P : Set (Fin w))
    (R : ListRequest m n k w b) (on : ScheduledAnalyticAnswer.On c₀ input H rm S place A P)
    (advance : ∀ e ∈ P, LaterRequestExtension ((A.working S).member e) (R.member e))
    {zone : Set (ComplexSpace n)} (opened : IsOpen zone) (centre : Blueprint.complexify b ∈ zone)
    (covers : AnalyticCallerFits H rm free S place A P R → closure R.controls.ordinary.larger ⊆ zone) :
    ∃ room : OrdinaryRoom n b, room.smaller ⊆ R.controls.ordinary.smaller ∧
      room.larger ⊆ R.controls.ordinary.larger ∧ closure room.larger ⊆ zone ∧
      (∀ e ∈ P, place e = none → FitsAll (core H rm) room ((analyticClosure H rm).next (R.member e))) ∧
      (AnalyticCallerFits H rm free S place A P R → R.controls.ordinary.larger ⊆ room.larger) := by
  classical
  by_cases fit : AnalyticCallerFits H rm free S place A P R
  · refine ⟨R.controls.ordinary, subset_rfl, subset_rfl, covers fit, ?_, fun _ => subset_rfl⟩
    intro e he q
    have old := (on.2.2 e he).2.1
    have ask := fit e he
    rw [q] at old ask
    have sub := (refines_iff.mp (advance e he).1).1.larger
    have known : FitsAll (core H rm) R.controls.ordinary (A.items e) :=
      FitsAll.demands old.2 (closure_mono sub) subset_rfl (fun _ h => h) (fun _ h => h)
    have new : OrdinaryRoomFits (core H rm) ((A.items e).withRoom R.controls.ordinary) (R.member e) :=
      fits_base ask ⟨subset_rfl, subset_rfl, fun _ h => h, fun _ h => h, subset_rfl, fun _ h => h⟩ subset_rfl
    exact known.union ((analyticClosure H rm).next_fits old.1 new)
  · let need := fun e => (analyticClosure H rm).next (R.member e)
    let active := Finset.univ.filter fun e => e ∈ P ∧ place e = none
    let requests := active.toList
    let combined := gatherDemands R.controls need requests
    obtain ⟨inner, small, large, sub⟩ := exists_roomWithin R.controls.ordinary (opened.mem_nhds centre)
    obtain ⟨room, sm, lg, fitted⟩ := exists_fittingRoom (core H rm) combined inner
    refine ⟨room, sm.trans small, lg.trans large, (closure_mono lg).trans sub, ?_, fun h => (fit h).elim⟩
    intro e he q
    have listed : e ∈ requests := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, q⟩)
    have demands : DemandsIn (need e) combined := gatherDemands_contains need requests listed
    exact fitted.demands subset_rfl demands.labels demands.uses demands.transitions

theorem scheduledAnalyticRoomKept (A A' : ScheduledAnalyticAnswer S w) (P : Set (Fin w))
    (R : ListRequest m n k w b) (on : ScheduledAnalyticAnswer.On c₀ input H rm S place A' P)
    (items : ∀ e ∈ P, A'.items e = preparedAppendLaterItems H rm (S.working A'.inner) (R.member e) (place e))
    (fits : AnalyticCallerFits H rm free S place A P R)
    (kept : R.controls.ordinary.larger ⊆ (S.working A'.inner).controls.ordinary.larger) :
    ∀ e ∈ P, OrdinaryRoomFits (extendedList Y newAtom (place e)).core
      (((A.working S).member e).withRoom R.controls.ordinary) ((A'.working S).member e) := by
  intro e he
  have one := ScheduledAnalyticAnswer.on_subset c₀ input H rm S place A' (singleton_subset_iff.mpr he) on
  have full := (preparedAppendFitsAt c₀ input H rm free S A'.inner (A'.items e) (place e)
    (ScheduledAnalyticAnswer.single c₀ input H rm S place A' e one) (on.2.2 e he).1 (on.2.2 e he).2.1).1
  have all : FitsAll (extendedList Y newAtom (place e)).core R.controls.ordinary ((A'.working S).member e) :=
    FitsAll.demands full (closure_mono kept) subset_rfl (fun _ h => h) (fun _ h => h)
  refine all.over ?_
  intro U mem fresh
  change U ∈ (A'.items e).ordinaryDomainRequirements at mem
  rw [items e he] at mem
  apply (fits e he).2.1 U _ fresh
  cases h : place e <;> rw [h] at mem <;> exact mem

#print axioms scheduledAnalyticBox
#print axioms scheduledAnalyticRoomKept

end Hilbert16.CleanRoom.PositiveAnalytic
