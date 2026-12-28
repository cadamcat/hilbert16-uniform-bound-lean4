import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestEquations
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The real map of the matched prepared graph steps -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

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

variable (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
  {idx : Fin q → Fin (dU + 1)} {regularU : Stage.Regular YU idx}
  {regularW : Stage.Regular YW (p.slot ∘ idx)}
  (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regularU) YU BU)
  (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regularW) YW BW)
  (out : ScheduledPreparedRetention (HU.implicit idx HU.solverReady regularU old).endpoint
    (HW.implicit (p.slot ∘ idx) HW.solverReady regularW new).endpoint)

/-- At the corresponding admitted point, the refined branch is a root
of the original equation in its uniqueness ball.
Source: `04-calculus.tex:675–687,943–953,1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem solved_input_eq (x : Space (NW + KW))
    (newRoom : x ∈ (new.slots 0).core.realDomain)
    (oldRoom : out.project x ∈ old.room.problem.sourceDomain)
    (oldBall : new.branch.value x ∈ closedBall old.room.problem.root old.room.problem.radius)
    (project : p.project (realOrdinaryGraphInput x (new.branch.value x)) =
      realOrdinaryGraphInput (out.project x) (new.branch.value x))
    (atInput : p.AtPoint ((new.scalarMap 0).map x)) :
    p.project ((new.scalarMap 0).map x) = (old.scalarMap 0).map (out.project x) := by
  have newInside := (new.pulled 0).room newRoom
  have newSource := new.graph.source_room x newInside.1 newInside.2
  have newEquation := new.branch.equation x newSource
  rw [new.room.actual_equation] at newEquation
  have newValues (i : Fin q) : (YW (p.slot (idx i))).value ((new.scalarMap 0).map x) = 0 := by
    have value := Stage.equation_value YW (p.slot ∘ idx) HW.solverReady regularW i _
      ((new.scalarMap 0).admissible x newRoom)
    exact value.symm.trans (((Stage.system YW (p.slot ∘ idx) HW.solverReady regularW).equation_append
      x (new.branch.value x) i).symm.trans (congrFun newEquation i))
  have oldEquation : old.room.problem.equation (Fin.append (out.project x) (new.branch.value x)) = 0 := by
    rw [old.room.actual_equation]
    funext i
    have domain : realOrdinaryGraphInput (out.project x) (new.branch.value x) ∈ (YU 0).core.realDomain :=
      project ▸ atInput.original
    refine ((Stage.system YU idx HU.solverReady regularU).equation_append _ _ i).trans
      ((Stage.equation_value YU idx HU.solverReady regularU i _ domain).trans ?_)
    rw [← project]
    exact (atInput.value (idx i)).symm.trans (newValues i)
  have root := old.branch.unique _ oldRoom _ oldBall oldEquation
  change p.project (realOrdinaryGraphInput x (new.branch.value x)) =
    realOrdinaryGraphInput (out.project x) (old.branch.value (out.project x))
  rw [project, root]

/-- Equality of the selected real graph maps pulls back all retained
scalars and scales on the actual matched domains.
Source: `04-calculus.tex:210–241,943–953,1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem solved_atPoint (x : Space (NW + KW))
    (newRoom : x ∈ (new.slots 0).core.realDomain)
    (oldRoom : out.project x ∈ (old.slots 0).core.realDomain)
    (nodes : out.node = p.node) (slots : out.slot = p.slot)
    (map : p.project ((new.scalarMap 0).map x) = (old.scalarMap 0).map (out.project x))
    (atInput : p.AtPoint ((new.scalarMap 0).map x)) : out.AtPoint x where
  target := newRoom
  original := oldRoom
  map := atInput.map.trans (congrArg HU.rootMap.map map)
  scale i := by
    change (new.slots 0).scale x (out.node i) = (old.slots 0).scale (out.project x) i
    rw [nodes]
    exact ((new.scalarMap 0).current_scale x newRoom (p.node i)).trans
      ((atInput.scale i).trans ((congrArg (fun y => (YU 0).scale y i) map).trans
        ((old.scalarMap 0).current_scale _ oldRoom i).symm))
  value i := by
    have newDomain := (new.ready.2.2.2 (p.slot i)).symm.subset newRoom
    have oldDomain := (old.ready.2.2.2 i).symm.subset oldRoom
    have slotEq : out.slot i = p.slot i :=
      congrArg (fun f : Fin (dU + 1) ↪o Fin (dW + 1) => f i) slots
    calc
      (new.slots (out.slot i)).value x = (new.slots (p.slot i)).value x := by rw [slotEq]
      _ = (YW (p.slot i)).value ((new.scalarMap 0).map x) :=
        (new.scalarMap (p.slot i)).actual_pullback x newDomain
      _ = (YU i).value (p.project ((new.scalarMap 0).map x)) := atInput.value i
      _ = (YU i).value ((old.scalarMap 0).map (out.project x)) := congrArg (YU i).value map
      _ = (old.slots i).value (out.project x) := ((old.scalarMap i).actual_pullback _ oldDomain).symm

#print axioms solved_input_eq
#print axioms solved_atPoint

end Hilbert16.CleanRoom.ScheduledPreparedRetention
