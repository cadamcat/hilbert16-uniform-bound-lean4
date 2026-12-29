import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveLimit
/-! # The real reference inputs selected by a regular solve -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

/-- At the anchors of the selected solve, its real map keeps the
original independent free values. The entire ordinary input converges
to the original base, including the corrected unknowns.
Source: `04-calculus.tex:675–687,943–953,1121–1133`; `05-elimination.tex:319–332,528–567`. -/
theorem solved_input_anchor_limits :
    (∀ a, packetFreeInput ((step.scalarMap 0).map (step.regime.point a)) =
      packetFreeInput (B.point (step.clock a))) ∧
    Tendsto (fun a => packetOrdinaryInput ((step.scalarMap 0).map (step.regime.point a)))
      atTop (𝓝 (Fin.append b u)) := by
  let earlier := reindex B step.clock step.strict
  have frozen (a : ℕ) : packetFreeInput (step.regime.point a) = packetFreeInput (earlier.point a) := by
    rw [step.regime_point]
    funext j
    change (Fin.append (fun i : Fin n => B.point (step.clock a) (Fin.castAdd k (Fin.castAdd q i)))
        (packetFreeInput (B.point (step.clock a)))) (Fin.natAdd n j) =
      packetFreeInput (B.point (step.clock a)) j
    exact Fin.append_right _ _ _
  have givesFree (a : ℕ) :
      packetFreeInput ((step.scalarMap 0).map (step.regime.point a)) = packetFreeInput (B.point (step.clock a)) := by
    have read : packetFreeInput ((step.scalarMap 0).map (step.regime.point a)) =
        packetFreeInput (step.regime.point a) := funext fun _ => Fin.append_right _ _ _
    exact read.trans (frozen a)
  have inside (a : ℕ) : step.regime.point a ∈ step.room.problem.sourceDomain := by
    have read := (step.pulled 0).room (step.regime.admissible a)
    exact step.graph.source_room _ read.1 read.2
  have roots := step.root_tends earlier (Eventually.of_forall inside) step.regime.ordinary_converges frozen
  have join : Continuous (fun v : Space n × Space q => Fin.append v.1 v.2 : Space n × Space q → Space (n + q)) :=
    (Fin.appendIsometry (α := ℝ) n q).continuous
  have both := step.regime.ordinary_converges.prodMk_nhds roots
  refine ⟨givesFree, ((join.tendsto (b, u)).comp both).congr fun a => ?_⟩
  funext j
  exact (Fin.append_left _ _ _).symm

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep
