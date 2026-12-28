import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestGraph
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained equation slots of the two prepared solves -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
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

/-- At the actual matched equation names, the old signed arrays give
the limiting equations of the two selected prepared solves.
Source: `04-calculus.tex:1090–1101,1107–1137`;
`05-elimination.tex:254–269,319–332`. -/
theorem limitingGraph_commutes (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
    {sub : ℕ → ℕ} (same : p.SameStage sub) (idx : Fin q → Fin (dU + 1))
    (regularU : Stage.Regular YU idx) (regularW : Stage.Regular YW (p.slot ∘ idx))
    (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regularU) YU BU)
    (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regularW) YW BW)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x) :
    coordinateSelector (𝕜 := ℝ) p.ordinary ∘ new.graph.ordinary.realInput =ᶠ[𝓝 bW]
      old.graph.ordinary.realInput ∘ (fun t => t ∘ sigma) := by
  apply old.limitingGraph_commutes new (coordinateSelector p.ordinary) (funext p.base) sigma select
  intro i
  have h := (same.arrays (idx i)).1 true 0
  rw [show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at h
  exact h

#print axioms limitingGraph_commutes

end Hilbert16.CleanRoom.ScheduledPreparedRetention
