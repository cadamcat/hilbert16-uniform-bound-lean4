import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolvedInputs
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Ordinary convergence of the selected graph on every input regime -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

/-- At the limiting unknown the selected real source points lie in
the preceding product. Transfer their free values to an earlier
regime and use the residual estimate there.
Source: `04-calculus.tex:561–586,675–687,943–953`, `05-elimination.tex:319–332,490–506`. -/
theorem branch_limit (W : PacketRegimeWitness (step.slots 0).core) :
    Tendsto (fun a => step.branch.value (W.point a)) atTop (𝓝 u) := by
  have inside (a : ℕ) : W.point a ∈ step.room.problem.sourceDomain := by
    have read := (step.pulled 0).room (W.admissible a)
    exact step.graph.source_room _ read.1 read.2
  let x (a : ℕ) := realOrdinaryGraphInput (W.point a) u
  have admitted (a : ℕ) : x a ∈ (Y 0).core.realDomain :=
    step.room.context_room _ (inside a) _ (mem_closedBall_self step.room.problem.radius_positive.le)
  have ord : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 (Fin.append b u)) := by
    have join : Continuous fun v : Space n => (Fin.append v u : Space (n + q)) :=
      (Fin.appendIsometry (α := ℝ) n q).continuous.comp (continuous_id.prodMk continuous_const)
    apply ((join.tendsto b).comp W.ordinary_converges).congr
    intro a
    funext j
    exact (Fin.append_left _ _ _).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra absent
  obtain ⟨s, hs, misses⟩ := extraction_of_frequently_atTop (not_eventually.mp absent)
  obtain ⟨t, ht, prior, eq⟩ := regimeAt_of_free (reindex W s hs) (Y 0).core (x ∘ s)
    (fun a => admitted (s a)) (ord.comp hs.tendsto_atTop)
    (fun _ _ => Fin.append_right _ _ _)
  have near := step.root_tends prior (y := W.point ∘ s ∘ t)
    (Eventually.of_forall fun a => inside (s (t a)))
    (W.ordinary_converges.comp (hs.comp ht).tendsto_atTop) (by
      intro a
      rw [eq]
      exact funext fun _ => (Fin.append_right _ _ _).symm)
  obtain ⟨a, ha⟩ := (near.eventually (ball_mem_nhds _ hε)).exists
  exact misses (t a) (mem_ball.mp ha)

/-- Include the independent ordinary coordinates along with the
actual solved unknowns. -/
theorem solved_limit (W : PacketRegimeWitness (step.slots 0).core) :
    Tendsto (fun a => packetOrdinaryInput ((step.scalarMap 0).map (W.point a)))
      atTop (𝓝 (Fin.append b u)) := by
  have join : Continuous (fun v : Space n × Space q => Fin.append v.1 v.2 : Space n × Space q → Space (n + q)) :=
    (Fin.appendIsometry (α := ℝ) n q).continuous
  have both := W.ordinary_converges.prodMk_nhds (step.branch_limit W)
  apply ((join.tendsto (b, u)).comp both).congr
  intro a
  exact funext fun _ => (Fin.append_left _ _ _).symm

#print axioms branch_limit
#print axioms solved_limit

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep
