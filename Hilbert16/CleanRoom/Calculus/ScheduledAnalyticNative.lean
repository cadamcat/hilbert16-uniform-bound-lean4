import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticChart
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticSources
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledFitHistory
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWords
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFreeCeilings
import Hilbert16.CleanRoom.Calculus.ScheduledFreeSources
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPricedLater
import Hilbert16.CleanRoom.Calculus.ScheduledRecordedClass
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedInitial
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedLater
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedSources
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # The common chart and answer data for an analytic append

A wider power supplies the cleanup windows. At the working power
use the old frame itself for the native histories. The same chosen
answer supplies the later finite reservations, the short columns
and the precision of every selected occurrence.
Source: `03-separation.tex:91–112,142–147,191–205,1335–1354`,
`04-calculus.tex:34–77,223–241,407–432,494–537,623–652,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

def NativeInventory (V : ServedChart C) (order : ℕ) (L : Fin w → FrameAtom C)
    (inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain) (stable : Prop) : Prop :=
  ∃ (g : Fin w → PacketRequest m n k b → ℝ)
    (shape : ∀ i P Q, P.SameGrowthShape Q → g i P = g i Q) (D : PreparedListAnswerData V L g),
    D.ShortWindows ∧ D.MeasuredFirst ∧ D.FixedWordsLater ∧ D.ReservedLater ∧
      (stable → D.EntryContinuations) ∧
      ∃ head : NativeHead D shape inside, head.context.coherenceOrder = order

set_option maxHeartbeats 4800000 in
theorem ScheduledSourcedChart.analyticInventoryAt (old : ScheduledSourcedChart V near order Y)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    (windows : ∀ N, BandwiseFit c input H rm V old.growth N)
    (preserves : SourcePlanPreserves (core H rm))
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (inside : ∀ i, (extendedList Y (analyticAtom H rm free) (place i)).core.realDomain ⊆ C.realDomain) :
    NativeInventory V order (fun i => extendedList Y (analyticAtom H rm free) (place i)) inside
      (BandwiseFit.UniformGeometry windows) := by
  let S := old.answers.toPreparedListAnswerData
  obtain ⟨ceiling, pos, joinless⟩ :=
    S.freeSources_of_joinless old.shape old.law.inside old.joinless
  let D := S.belowFree ceiling
  let E := D.settle old.shape
  have sources (i) : D.LocalSources old.shape i (old.law.inside i) :=
    S.localSources_belowFree old.shape old.law.inside ceiling i (old.sources i)
  have short : E.ShortWindows := (old.short.belowFree ceiling).settle old.shape
  have floors : D.UniformFloors := old.floors.belowFree ceiling pos
  have marks (i) : TerminalMarksFree (T.core i).toPacketAtlas := isInput i ▸ old.law.marks (input i)
  have backgrounds (i) (l) : TerminalMarksFree ((T.core i).backgroundAtlas l) := by
    rw [T.backgroundAtlas i]
    exact old.law.background_marks l
  let answers := scheduledAnalyticData c input H rm free E place isContext isInput ordinary.ge
    marks backgrounds positive
  let shape := analyticGrowth_shape c input H place old.growth old.shape
  let condition := fun i R => place i = none → BandwiseFit.Recorded windows R
  let head : NativeHead answers shape inside :=
    ⟨old.context, old.carrier, old.receipts, old.retained, old.context_rate, old.context_classes,
      old.context_inputs,
      scheduledAnalyticLocalSources c input H rm free D old.shape place isContext isInput ordinary.ge
        marks backgrounds positive old.law.inside inside sources,
      scheduledAnalyticJoinless c input H rm free D old.shape place isContext isInput ordinary.ge
        marks backgrounds positive old.law.inside inside joinless⟩
  have shortAt := scheduledAnalyticData_short c input H rm free E place isContext isInput
    ordinary.ge marks backgrounds positive short
  refine ⟨_, shape, answers.tracked condition, shortAt.tracked condition, ?_, ?_, ?_, ?_, head.tracked condition, ?_⟩
  · exact scheduledTrackedInitial c input H rm free D old.shape place isContext isInput ordinary.ge
      marks backgrounds positive floors (BandwiseFit.tracked windows)
  · intro a P some on R₀ limit
    obtain ⟨B, r, pos, select⟩ := scheduledTrackedLater c input H rm free D old.shape place
      isContext isInput ordinary.ge marks backgrounds positive windows floors injective preserves a P some on R₀ limit
    refine ⟨B, r, pos, fun R joins same jet taylor advance held entries words => ?_⟩
    obtain ⟨next, chosen, floor, bounds, _⟩ :=
      select R joins same jet taylor advance held entries (fun e he _ => Or.inr (words e he))
    exact ⟨next, chosen, floor, bounds⟩
  · exact scheduledTrackedReserved c input H rm free D old.shape place isContext isInput ordinary.ge
      marks backgrounds positive windows floors injective preserves
  · intro stable a P some on R₀ limit
    obtain ⟨B, r, pos, select⟩ := scheduledTrackedLater c input H rm free D old.shape place
      isContext isInput ordinary.ge marks backgrounds positive windows floors injective preserves a P some on R₀ limit
    exact ⟨B, r, pos, fun R joins same jet taylor advance held entries =>
      select R joins same jet taylor advance held entries (fun _ _ _ => Or.inl stable)⟩
  · exact old.context_order

theorem ScheduledSourcedChart.analyticInventory (old : ScheduledSourcedChart V near order Y)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    (windows : ∀ N, BandwiseFit c input H rm V old.growth N)
    (preserves : SourcePlanPreserves (core H rm)) :
    NativeInventory V order (Fin.snoc Y (analyticAtom H rm free)) (fun i =>
      (old.appendGeometry (analyticAtomOn old.law c input H rm free ordinary isContext isInput) i).domain.subset)
      (BandwiseFit.UniformGeometry windows) := by
  let Z := analyticAtom H rm free
  have same : Fin.snoc (α := fun _ => FrameAtom C) Y Z = fun e => extendedList Y Z (finSuccEquivLast e) := by
    funext e
    refine Fin.lastCases ?_ (fun i => ?_) e
    · rw [Fin.snoc_last, finSuccEquivLast_last]
      rfl
    · rw [Fin.snoc_castSucc, finSuccEquivLast_castSucc]
      rfl
  suffices all : ∀ L : Fin (v + 1) → FrameAtom C, L = Fin.snoc Y Z →
      ∀ inside, NativeInventory V order L inside (BandwiseFit.UniformGeometry windows) from all _ rfl _
  intro L eq inside
  rw [same] at eq
  subst L
  exact old.analyticInventoryAt c input H rm free ordinary isContext isInput positive windows preserves
    finSuccEquivLast finSuccEquivLast.injective inside

#print axioms ScheduledSourcedChart.analyticInventoryAt
#print axioms ScheduledSourcedChart.analyticInventory

end Hilbert16.CleanRoom.Route
