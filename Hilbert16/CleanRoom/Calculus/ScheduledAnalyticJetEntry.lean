import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticEntry
import Hilbert16.CleanRoom.Calculus.ScheduledChildInduction
/-! # The common angular geometry for an analytic operation

Use the first smaller power for the gap and child readings
and the next one for the operation. Both changes preserve the
ordinary frame, the mark and the coherence order.
Source: `04-calculus.tex:223–231,407–432,494–537,623–652,795–869`. -/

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

end Hilbert16.CleanRoom.Route.SourcedAtPowers
