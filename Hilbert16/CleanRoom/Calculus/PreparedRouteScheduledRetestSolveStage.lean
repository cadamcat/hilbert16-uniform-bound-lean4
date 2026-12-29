import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveNames
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveCommon
/-! # The same-stage receipt of the actual paired regular solves -/

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}
  (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
  {idx : Fin q → Fin (dU + 1)} {regularU : Stage.Regular YU idx}
  {regularW : Stage.Regular YW (p.slot ∘ idx)}
  (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regularU) YU BU)
  (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regularW) YW BW)

/-- Erasing the same unknown block compares the actual solved anchors
on the selected clock through the original solve.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem solved_anchors_on_clock (σ : Fin NU ↪ Fin NW) (base : ∀ i, bW (σ i) = bU i)
    (kept : ∀ i, p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i))
    {sub : ℕ → ℕ} {compare : Fin (dU + 1) → Prop} (same : p.SameStage (old.clock ∘ sub) compare) :
    ∀ᶠ a in atTop, (p.afterSolve old new σ base).project (new.regime.point a) =
      old.regime.point ((sub ∘ new.clock) a) := by
  filter_upwards [new.strict.tendsto_atTop.eventually same.anchors] with a oldHit
  rw [new.regime_point, old.regime_point]
  exact (p.afterSolve_erase old new σ base kept (BW.point (new.clock a))).trans
    (congrArg (eraseGraphState (n := NU) (k := KU) (q := q)) oldHit)

end Hilbert16.CleanRoom.ScheduledPreparedRetention
