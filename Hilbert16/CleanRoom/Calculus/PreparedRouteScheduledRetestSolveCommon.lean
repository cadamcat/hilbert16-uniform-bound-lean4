import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveUniform
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The common real neighborhood of the selected paired solves -/

set_option autoImplicit false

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

variable (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
  {idx : Fin q → Fin (dU + 1)} {regularU : Stage.Regular YU idx}
  {regularW : Stage.Regular YW (p.slot ∘ idx)}
  (old : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regularU) YU BU)
  (new : ScheduledPreparedRegularStep (Stage.system YW (p.slot ∘ idx) HW.solverReady regularW) YW BW)
  (out : ScheduledPreparedRetention (HU.implicit idx HU.solverReady regularU old).endpoint
    (HW.implicit (p.slot ∘ idx) HW.solverReady regularW new).endpoint)

set_option maxHeartbeats 1400000 in
/-- The selected paired regular solves agree on a fixed ordinary
neighborhood at the matched anchors. Each selected free value receives
its own open neighborhood. The two graph maps agree on this room.
Source: `04-calculus.tex:675–687,943–953,1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem solved_common {before sub : ℕ → ℕ} {compare : Fin (dU + 1) → Prop}
    (same : p.SameStage before compare)
    (points : ∀ᶠ a in atTop, out.project (new.regime.point a) = old.regime.point (sub a))
    (nodes : out.node = p.node) (slots : out.slot = p.slot)
    (project : ∀ (x : Space (NW + KW)) (v : Space q),
      p.project (realOrdinaryGraphInput x v) = realOrdinaryGraphInput (out.project x) v) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Space (NW + KW), dist (packetOrdinaryInput x) bW < r →
        dist (packetFreeInput x) (packetFreeInput (new.regime.point a)) < ε →
        out.AtPoint x ∧ p.project ((new.scalarMap 0).map x) = (old.scalarMap 0).map (out.project x) := by
  obtain ⟨r₀, hr₀, oldCompare⟩ := same.common
  obtain ⟨rD, hrD, domains⟩ := out.common_slice points
  let δ := min old.room.problem.radius r₀ / 2
  have positive : 0 < δ := half_pos (lt_min old.room.problem.radius_positive hr₀)
  let earlier := reindex BW new.clock new.strict
  have frozen (a : ℕ) : packetFreeInput (new.regime.point a) = packetFreeInput (earlier.point a) := by
    rw [new.regime_point]
    funext j
    change (Fin.append (fun i : Fin NW => BW.point (new.clock a) (Fin.castAdd KW (Fin.castAdd q i)))
        (packetFreeInput (BW.point (new.clock a)))) (Fin.natAdd NW j) =
      packetFreeInput (BW.point (new.clock a)) j
    exact Fin.append_right _ _ _
  obtain ⟨rB, hrB, _, roots⟩ := new.root_uniform new.regime earlier frozen positive
  let r := min rD (min rB r₀) / 2
  have hr : 0 < r := half_pos (lt_min hrD (lt_min hrB hr₀))
  have beforeDomains : ∀ᶠ a in atTop, ∀ t ∈ closedBall bW r,
      let x := Fin.append t (packetFreeInput (new.regime.point a))
      x ∈ (new.slots 0).core.realDomain ∧ out.project x ∈ (old.slots 0).core.realDomain := by
    filter_upwards [domains] with a got
    intro t ht
    exact got t (closedBall_subset_closedBall
      ((half_le_self (le_min hrD.le (le_min hrB.le hr₀.le))).trans (min_le_left _ _)) ht)
  let map := (new.scalarMap 0).map
  let Dreal := (new.slots 0).core.realDomain
  have mapCont : ContinuousOn map Dreal :=
    fun x hx => ((new.scalarMap 0).analytic x hx).continuousAt.continuousWithinAt
  have rootCont : ContinuousOn new.branch.value Dreal := by
    intro x hx
    have inRoom := (new.pulled 0).room hx
    exact (new.branch.analytic x (new.graph.source_room x inRoom.1 inRoom.2)).continuousAt.continuousWithinAt
  have projectCont : Continuous (out.project (𝕜 := ℝ)) := by
    rw [out.project_eq]
    exact (coordinateSelector out.position).continuous
  have ordCont : Continuous (packetOrdinaryInput : Space ((NW + q) + KW) → Space (NW + q)) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd KW i)
  have freeCont : Continuous (packetFreeInput : Space ((NW + q) + KW) → Space KW) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd (NW + q) i)
  refine ⟨r, hr, ?_⟩
  filter_upwards [beforeDomains, roots, new.strict.tendsto_atTop.eventually oldCompare] with a inDomains inRoots compare
  obtain ⟨ε₀, positive₀, atOld⟩ := compare
  let w := packetFreeInput (new.regime.point a)
  let U := (Dreal ∩ out.project ⁻¹' (old.slots 0).core.realDomain) ∩
    (Dreal ∩ new.branch.value ⁻¹' ball u δ) ∩
    (Dreal ∩ (packetOrdinaryInput ∘ map) ⁻¹' ball (Fin.append bW u) r₀) ∩
    (Dreal ∩ (packetFreeInput ∘ map) ⁻¹' ball (packetFreeInput (BW.point (new.clock a))) ε₀)
  have openD := (new.slots 0).core.realDomain_open
  have openU : IsOpen U :=
    (((openD.inter ((old.slots 0).core.realDomain_open.preimage projectCont)).inter
      (rootCont.isOpen_inter_preimage openD isOpen_ball)).inter
      ((ordCont.comp_continuousOn mapCont).isOpen_inter_preimage openD isOpen_ball)).inter
      ((freeCont.comp_continuousOn mapCont).isOpen_inter_preimage openD isOpen_ball)
  have ordSmall : r < r₀ :=
    (half_lt_self (lt_min hrD (lt_min hrB hr₀))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have branchSmall : r < rB :=
    (half_lt_self (lt_min hrD (lt_min hrB hr₀))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have freeOn (x : Space (NW + KW)) : packetFreeInput (map x) = packetFreeInput x := by
    funext j
    exact Fin.append_right _ _ _
  have ordinaryOn (x : Space (NW + KW)) : packetOrdinaryInput (map x) =
      Fin.append (packetOrdinaryInput x) (new.branch.value x) := by
    funext j
    exact Fin.append_left _ _ _
  have slice (t : Space NW) (ht : t ∈ closedBall bW r) : Fin.append t w ∈ U := by
    let x := Fin.append t w
    have dom := inDomains t ht
    have root : new.branch.value x ∈ ball u δ := inRoots t (closedBall_subset_ball branchSmall ht)
    have oldOrd : packetOrdinaryInput (map x) ∈ ball (Fin.append bW u) r₀ := by
      rw [ordinaryOn]
      have ord : packetOrdinaryInput x = t := funext fun _ => Fin.append_left _ _ _
      rw [ord]
      change dist ((Fin.appendIsometry (α := ℝ) NW q) (t, new.branch.value x))
        ((Fin.appendIsometry (α := ℝ) NW q) (bW, u)) < r₀
      rw [(Fin.appendIsometry (α := ℝ) NW q).dist_eq, Prod.dist_eq, max_lt_iff]
      exact ⟨(mem_closedBall.mp ht).trans_lt ordSmall,
        (mem_ball.mp root).trans_le ((half_le_self (le_min old.room.problem.radius_positive.le hr₀.le)).trans
          (min_le_right _ _))⟩
    have oldFree : packetFreeInput (map x) ∈ ball (packetFreeInput (BW.point (new.clock a))) ε₀ := by
      rw [freeOn]
      have block : packetFreeInput x = w := funext fun _ => Fin.append_right _ _ _
      rw [block, show w = packetFreeInput (BW.point (new.clock a)) from frozen a]
      exact mem_ball_self positive₀
    exact ⟨⟨⟨dom, ⟨dom.1, root⟩⟩, ⟨dom.1, oldOrd⟩⟩, ⟨dom.1, oldFree⟩⟩
  obtain ⟨ε, hε, enlarged⟩ := free_room_of_compact_slice openU (closedBall bW r)
    (isCompact_closedBall _ _) w slice
  refine ⟨ε, hε, fun x ord free => ?_⟩
  have inU : x ∈ U := by
    have eq : Fin.append (packetOrdinaryInput x) (packetFreeInput x) = x := Fin.append_castAdd_natAdd
    rw [← eq]
    exact enlarged _ (mem_closedBall.mpr ord.le) _ free
  have oldInside := (old.pulled 0).room inU.1.1.1.2
  have oldSource := old.graph.source_room (out.project x) oldInside.1 oldInside.2
  have ballBound : δ ≤ old.room.problem.radius :=
    (half_le_self (le_min old.room.problem.radius_positive.le hr₀.le)).trans (min_le_left _ _)
  have oldBall : new.branch.value x ∈ closedBall old.room.problem.root old.room.problem.radius := by
    rw [old.room.root_eq]
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall ballBound)) inU.1.1.2.2
  have atInput : p.AtPoint (map x) := atOld _ inU.1.2.2 inU.2.2
  have maps := p.solved_input_eq old new out x inU.1.1.1.1 oldSource oldBall
    (project x (new.branch.value x)) atInput
  exact ⟨p.solved_atPoint old new out x inU.1.1.1.1 inU.1.1.1.2 nodes slots maps atInput, maps⟩

#print axioms solved_common

end Hilbert16.CleanRoom.ScheduledPreparedRetention
