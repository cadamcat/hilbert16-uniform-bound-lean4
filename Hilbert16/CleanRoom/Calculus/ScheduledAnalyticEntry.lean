import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticChart
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticNative
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFit
import Hilbert16.CleanRoom.Calculus.ScheduledCutInduction
import Hilbert16.CleanRoom.Calculus.ScheduledFitHistory
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWords
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPowerOperations
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedInduction
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The later analytic selections on a common ordinary domain

The wider chart supplies the gap and negative-child estimates. At
each smaller power the actual list answers then admit all subsequent
private word estimates on the held domains, with one measured floor.
Source: `03-separation.tex:91–147,191–205`,
`04-calculus.tex:34–77,223–231,407–432,494–537,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.SourcedAtPowers

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {order : ℕ}

set_option maxHeartbeats 4500000 in
theorem analyticEntry (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    (preserves : SourcePlanPreserves (core H rm))
    (gaps : ∀ e, CommonGapSelections (T.core e) V)
    (children : ∀ e, ∃ (D : PacketData (T.core e)) (rate : ℝ), 0 < rate ∧
      CarriedOn D V.chart V.power ∧ CommonChildSelections D V.mark rate)
    (p : ℝ) (low : 2 < p) (high : p ≤ V.atFloor.power) :
    let chart := V.atFloor.atPower p low high
    let list := Fin.snoc Y (analyticAtom H rm free)
    ∃ (g : Fin (v + 1) → PacketRequest m n k b → ℝ)
      (D : PreparedListAnswerData chart list g),
      D.ShortWindows ∧ D.MeasuredFirst ∧ D.EntryContinuations ∧
        ∃ area, Nonempty (ScheduledSourcedChart chart area order list) := by
  intro chart list
  obtain ⟨U, fixed⟩ := h.common
  obtain ⟨_, ⟨wide⟩⟩ := h.full
  have gap := high.trans_lt V.floorPower_lt
  obtain ⟨_, ⟨old⟩⟩ := h.charts p low gap.le
  have reads (i : Fin s) : ReadsAtMarks V.carrier V.mark (T.core i) :=
    isInput i ▸ wide.law.reads.2 (input i)
  obtain ⟨windows, stable⟩ := commonFit_of_scalar (G := old.growth) c input H rm fixed low gap
    wide.context.regime.flag_saturated reads gaps children
  obtain ⟨g, shape, D, short, initial, _, _, later, base, level⟩ :=
    old.analyticInventory c input H rm free ordinary isContext isInput positive windows preserves
  refine ⟨g, D, short, initial, later stable, ?_⟩
  exact wide.appendAnalyticData close operands c input H rm free ordinary isContext isInput
    low gap.le shape D short ⟨initial, later stable⟩ base level

#print axioms analyticEntry

end Hilbert16.CleanRoom.Route.SourcedAtPowers
