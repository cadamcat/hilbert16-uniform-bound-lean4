import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledForwardJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularBranchBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootsAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAccuracy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.LocalElimination.TestLaws
/-! # Bounds for the real equations and their root functions -/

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

theorem select_norm {a b d e : ℕ} (σ : Fin a → Fin b) (τ : Fin d → Fin e) :
    ‖select σ τ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  exact fun i => norm_le_pi_norm x (selectIndex σ τ i)

/-- The fields in the real square have bounded full derivatives
on one source neighborhood, at every fixed order.
Source: `04-calculus.tex:197–205,561–605,675–687`, `05-elimination.tex:319–332,490–506`. -/
theorem equation_jets (HU : ScheduledPreparedChain source freeU YU BU)
    (uncut : HU.endpoint.NoCut) (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (order : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in HU.endpoint.sourceFilter,
      x ∈ (YU 0).core.realDomain ∧
        ∀ j ≤ order, ‖iteratedFDeriv ℝ j (solveFields YU idx HU.solverReady reg) x‖ ≤ C := by
  have each (i : Fin q) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in HU.endpoint.sourceFilter,
      AnalyticAt ℝ (YU (idx i)).value x ∧ ∀ j ≤ order, ‖iteratedFDeriv ℝ j (YU (idx i)).value x‖ ≤ C := by
    let read : PacketFormula.ScheduledPreparedState.Reading YU BU (YU (idx i)).value :=
      ⟨PacketFormula.ScheduledPreparedState.initial HU.rawReady, idx i, fun _ _ => rfl⟩
    exact uncut.operand_jets read (HU.solverReady.2.1 (idx i)) order
  choose C hC bound using each
  have nonneg : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨_, nonneg, ?_⟩
  filter_upwards [uncut.source_inside, eventually_all.mpr bound] with x hx h
  refine ⟨hx, fun j hj => ?_⟩
  have smooth : ContDiffAt ℝ j (solveFields YU idx HU.solverReady reg) x :=
    (solveFields_contDiffOn j).contDiffAt ((YU 0).core.realDomain_open.mem_nhds hx)
  refine norm_iteratedFDeriv_pi_le smooth nonneg fun i => ?_
  have eq : (fun y => solveFields YU idx HU.solverReady reg y i) =ᶠ[𝓝 x] (YU (idx i)).value := by
    filter_upwards [(YU 0).core.realDomain_open.mem_nhds hx] with y hy
    exact solveFields_eq hy i
  refine (congrArg norm (eq.iteratedFDeriv ℝ j).eq_of_nhds).le.trans ?_
  exact ((h i).2 j hj).trans (Finset.single_le_sum (f := C) (fun l _ => (hC l).le) (Finset.mem_univ _))

theorem branch_jets (HU : ScheduledPreparedChain source freeU YU BU)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    (uncut : (HU.implicit idx HU.solverReady regU JU).endpoint.NoCut) (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in (HU.implicit idx HU.solverReady regU JU).endpoint.sourceFilter,
      y ∈ JU.room.problem.sourceDomain ∧
        ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j JU.branch.value y‖ ≤ C := by
  obtain ⟨C, hC, bound⟩ := scheduled_regular_branch_uniform_jets JU order
  let J := (HU.implicit idx HU.solverReady regU JU).endpoint
  refine ⟨C, hC, ScheduledPreparedEndpoint.source_of_sequences (D := J) ?_⟩
  intro s z hs near
  have inside := (near.tendsto_source hs).eventually uncut.source_inside
  filter_upwards [inside, bound z s (near.tracks hs) inside] with a ha jets
  have on := (JU.pulled 0).room ha
  exact ⟨JU.graph.source_room _ on.1 on.2, jets⟩

#print axioms select_norm
#print axioms equation_jets
#print axioms branch_jets

end Hilbert16.CleanRoom.Route.ScheduledRoots
