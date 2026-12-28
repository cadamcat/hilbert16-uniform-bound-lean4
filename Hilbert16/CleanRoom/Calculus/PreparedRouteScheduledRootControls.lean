import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Derivative bounds of the two branches on a common product -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route.ScheduledRoots

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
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

variable {idx : Fin q → Fin (dU + 1)} {idxW : Fin q → Fin (dW + 1)}
  {regU : Stage.Regular YU idx} {regW : Stage.Regular YW idxW}

variable (R : ScheduledReplayPair HU.endpoint HW.endpoint)
  (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
  (JW : ScheduledPreparedRegularStep (Stage.system YW idxW HW.solverReady regW) YW BW)
  (σ : Fin NU → Fin NW) (keep : ∀ i, R.ordinary i = passiveSigma σ q i)
  (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = JU.clock ∘ t)

include keep ht clock in
/-- Uniform forward control of both branches on the receiving
neighborhood. The lifted root lies in the old uniqueness ball
before any quantitative comparison is invoked.
Source: `05-elimination.tex:319–332,474–506,528–556`. -/
theorem branch_controls (order : ℕ) :
    let τ : Fin KU → Fin KW := R.free
    let π := select σ τ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in (HW.implicit idxW HW.solverReady regW JW).endpoint.sourceFilter,
      y ∈ JW.room.problem.sourceDomain ∧ π y ∈ JU.room.problem.sourceDomain ∧
      JW.branch.value y ∈ closedBall JU.room.problem.root JU.room.problem.radius ∧
      ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j JW.branch.value y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ j (JU.branch.value ∘ π) y‖ ≤ C := by
  intro τ π
  let J := (HW.implicit idxW HW.solverReady regW JW).endpoint
  have good := uncut HW JW R.uncut
  obtain ⟨C, hC, bounds⟩ := branch_jets HW JW good order
  obtain ⟨D, _, old⟩ := branch_jets HU JU (uncut HU JU R.center) order
  have maps := (selected R JU JW σ keep t clock).tendsto_source (ht.comp JW.strict)
  have close : ∀ᶠ y in J.sourceFilter, JW.branch.value y ∈ closedBall JU.room.problem.root JU.room.problem.radius := by
    refine good.source_test ?_
    intro W
    rw [JU.room.root_eq]
    exact (JW.branch_limit W).eventually (closedBall_mem_nhds _ JU.room.problem.radius_positive)
  refine ⟨max C D, hC.le.trans (le_max_left _ _), ?_⟩
  filter_upwards [bounds, maps.eventually old, close] with y fresh prior near
  refine ⟨fresh.1, prior.1, near, fun j pos hj => ⟨(fresh.2 j pos hj).trans (le_max_left _ _), ?_⟩⟩
  have smooth : ContDiffOn ℝ order JU.branch.value JU.room.problem.sourceDomain :=
    fun x hx => (JU.branch.analytic _ hx).contDiffAt.contDiffWithinAt
  exact (norm_iteratedFDeriv_comp_clm_le π (select_norm _ _) JU.room.problem.source_open
    smooth prior.1 hj).trans ((prior.2 j pos hj).trans (le_max_right _ _))

#print axioms branch_controls

end Hilbert16.CleanRoom.Route.ScheduledRoots
