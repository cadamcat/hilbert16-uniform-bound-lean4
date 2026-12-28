import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticEntry
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledChildInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common angular geometry for an analytic operation

Use the first smaller power for the gap and child readings
and the next one for the operation. Both changes preserve the
ordinary frame, the mark and the coherence order.
Source: `04-calculus.tex:223–231,407–432,494–537,623–652,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.SourcedAtPowers

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {order : ℕ}

set_option maxHeartbeats 2600000 in
theorem analyticJetEntry (h : SourcedAtPowers V order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (c : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
    (free : rm.free = C.freeDomain) (ordinary : rm.ordinary = C.ordinaryDomain)
    (isContext : (Y c).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
    (positive : ∀ i, (T.core i).tree.array.IsPositive)
    (preserves : SourcePlanPreserves (core H rm)) :
    let chart := V.atFloor.atFloor
    let list := Fin.snoc Y (analyticAtom H rm free)
    ∃ (g : Fin (v + 1) → PacketRequest m n k b → ℝ)
      (D : PreparedListAnswerData chart list g),
      D.ShortWindows ∧ D.MeasuredFirst ∧ D.EntryContinuations ∧
        ∃ area, Nonempty (ScheduledSourcedChart chart area order list) := by
  have middle : SourcedAtPowers V.atFloor order Y := h.atPower V.two_lt_floorPower V.floorPower_lt.le
  obtain ⟨_, ⟨base⟩⟩ := middle.full
  obtain ⟨gaps, children⟩ := base.operandGeometry input isInput positive
    (h.scalarBelow close operands V.two_lt_floorPower V.floorPower_lt)
  exact middle.analyticEntry close operands c input H rm free ordinary isContext isInput positive
    preserves gaps children V.atFloor.floorPower V.atFloor.two_lt_floorPower le_rfl

#print axioms analyticJetEntry

end Hilbert16.CleanRoom.Route.SourcedAtPowers
