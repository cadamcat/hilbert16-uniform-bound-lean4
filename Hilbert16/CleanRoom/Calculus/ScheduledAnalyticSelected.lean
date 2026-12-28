import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticRooms
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The later analytic answer from the chosen operand answer

Only the occurrences in the active part enter the joint demand.
The selected old answer pays these demands and the same ordinary
box whenever the caller fits. The new occurrence uses the reserved
zero-prefix estimates on that answer's literal controls.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,141–158,245–306,417–429,494–537`. -/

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

local notation "dataAt" => scheduledAnalyticData c₀ input H rm free S place
  isContext isInput ordinary marks backgrounds positive

set_option maxHeartbeats 3200000 in
theorem scheduledAnalyticSelected (A : ScheduledAnalyticAnswer S w) (P : Set (Fin w))
    (some : P.Nonempty) (on : ScheduledAnalyticAnswer.On c₀ input H rm S place A P)
    (R : ListRequest m n k w b)
    (later : ∀ e ∈ P, LaterRequestExtension ((A.working S).member e) (R.member e))
    (controls : PacketRequest m n k b) (pays : PaysControls R.controls controls)
    (joins : controls.retainedJoins = R.controls.retainedJoins)
    (fit : ∀ e ∈ P, place e = none → FitsAll (core H rm) controls.ordinary ((analyticClosure H rm).next (R.member e)))
    (keep : AnalyticCallerFits H rm free S place A P R → R.controls.ordinary.larger ⊆ controls.ordinary.larger)
    (a : S.Answer)
    (selected : S.FittedLater A.inner (appendReads c₀ input place P)
      (preparedAppendGather c₀ input H rm S place A.inner P R controls) a)
    {r : ℝ} (pos : 0 < r) (floor : S.FullFloor a (appendReads c₀ input place P) r pos)
    {reserve : ℝ} (reserve0 : 0 ≤ reserve)
    (admission : ∀ e ∈ P, place e = none → PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
      (S.working a).controls ((analyticClosure H rm).next (R.member e)) reserve reserve0) :
    ∃ B : ScheduledAnalyticAnswer S w, (dataAt).FittedLater A P R B ∧ B.inner = a ∧ B.floor = r ∧ B.analyticReserve = reserve ∧
      ∀ e, place e = none → B.items e = (analyticClosure H rm).next (R.member e) := by
  obtain ⟨active, each, retained, fitted⟩ := selected
  obtain ⟨i, hi⟩ := some
  let x := appendOperand c₀ input (place i) none
  have observed := each x ⟨i, hi, none, rfl⟩
  have common : PaysControls controls (S.working a).controls := (pays_iff.mp observed.1).1.of_withItems
  have previous := (later_withItems.mp observed.2).1
  have reached := preparedAppendGather_reached c₀ input H rm S place A.inner a P R controls
    (fun e he => (each e he).1)
  have covers (e) (he : e ∈ P) (q : place e = none) :
      FitsAll (core H rm) (S.working a).controls.ordinary ((analyticClosure H rm).next (R.member e)) :=
    (fit e he q).demands (closure_mono common.controls.larger) subset_rfl (fun _ h => h) (fun _ h => h)
  obtain ⟨data, advance⟩ := preparedAppendLaterData_of_selected c₀ input H rm S place (A.working S)
    P R a (pays.trans common) previous later reached covers
  let items := fun e => preparedAppendLaterItems H rm (S.working a) (R.member e) (place e)
  let B : ScheduledAnalyticAnswer S w := ⟨a, items, reserve, reserve0, r, pos⟩
  have ready : ScheduledAnalyticAnswer.On c₀ input H rm S place B P := by
    refine ⟨active, floor, fun e he => ⟨(data e he).1, (data e he).2, fun q => ?_⟩⟩
    change PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
      (S.working a).controls (items e) reserve reserve0
    rw [show items e = (analyticClosure H rm).next (R.member e) by simp only [items, q, preparedAppendLaterItems]]
    exact admission e he q
  refine ⟨B, ⟨ready, advance, retained.trans joins, fun fits => ?_⟩, rfl, rfl, rfl, fun e h => by
    simp only [B, items, preparedAppendLaterItems, h]⟩
  have closed (e) (he : e ∈ P) (q : place e = none) : ClosedDemands (core H rm) (A.items e) := by
    have old := (on.2.2 e he).2.1
    rw [q] at old
    exact old.1
  have gathered := preparedAppendGather_fits c₀ input H rm free S place A.inner P R controls A.items
    (fun e he => (on.2.2 e he).1) closed isContext isInput pays.controls.larger fits
  have room := (keep fits).trans (fitted (fun y _ => gathered y)).1
  exact ⟨room, scheduledAnalyticRoomKept c₀ input H rm free S place A B P R ready (fun _ _ => rfl) fits room⟩

#print axioms scheduledAnalyticSelected

end Hilbert16.CleanRoom.PositiveAnalytic
