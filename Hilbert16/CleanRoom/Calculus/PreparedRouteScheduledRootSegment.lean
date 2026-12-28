import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.Square
/-! # A common convex set for the two graph inputs -/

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
/-- Both graph inputs select points of the same center ball.
Its inverse image under the linear selection contains their
entire segment. The old equation jets are uniformly bounded there.
Source: `05-elimination.tex:319–332,474–506,528–556`. -/
theorem common_segment (order : ℕ) :
    let τ : Fin KU → Fin KW := R.free
    let π := select (passiveSigma σ q) τ
    let U := solveFields YU idx HU.solverReady regU ∘ π
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in (HW.implicit idxW HW.solverReady regW JW).endpoint.sourceFilter,
      ∃ V : Set (Space ((NW+q)+KW)), Convex ℝ V ∧
        realOrdinaryGraphInput y (JW.branch.value y) ∈ V ∧
        realOrdinaryGraphInput y (JU.branch.value (select σ τ y)) ∈ V ∧
        ∀ x ∈ V, ContDiffAt ℝ order U x ∧ ∀ j ≤ order, ‖iteratedFDeriv ℝ j U x‖ ≤ M := by
  intro τ π U
  let J := (HW.implicit idxW HW.solverReady regW JW).endpoint
  obtain ⟨M, hM, bound⟩ := equation_jets HU R.center idx regU order
  obtain ⟨r, hr, estimates⟩ := HU.endpoint.source_eventually.mp bound
  obtain ⟨a, ha, new⟩ := R.maps.comp (sends HW JW R.uncut) JW.strict r hr
  obtain ⟨b, hb, old⟩ := (sends HU JU R.center).comp (selected R JU JW σ keep t clock)
    (ht.comp JW.strict) r hr
  refine ⟨M, hM, ?_⟩
  apply J.source_eventually.mpr
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [new, old, (R.strict.comp JW.strict).tendsto_atTop.eventually estimates] with l fresh prior jets y hy
  let V := HU.endpoint.sourceBall r (R.clock (JW.clock l))
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  refine ⟨π ⁻¹' V, convex.linear_preimage π.toLinearMap, ?_, ?_, ?_⟩
  · have h := fresh (ScheduledPreparedEndpoint.sourceBall_mono (min_le_left _ _) l hy)
    have eq : (R.ordinary : Fin (NU+q) → Fin (NW+q)) = passiveSigma σ q := funext keep
    change select R.ordinary τ ((JW.scalarMap 0).map y) ∈ V at h
    rw [eq] at h
    exact h
  · have h := prior (ScheduledPreparedEndpoint.sourceBall_mono (min_le_right _ _) l hy)
    change select (passiveSigma σ q) τ (realOrdinaryGraphInput y (JU.branch.value (select σ τ y))) ∈
      HU.endpoint.sourceBall r (R.clock (JW.clock l))
    erw [select_graphInput σ τ y (JU.branch.value (select σ τ y)), clock]
    exact h
  · intro x hx
    obtain ⟨inside, all⟩ := jets (π x) hx
    have smooth : ContDiffAt ℝ order (solveFields YU idx HU.solverReady regU) (π x) :=
      (solveFields_contDiffOn order).contDiffAt ((YU 0).core.realDomain_open.mem_nhds inside)
    refine ⟨smooth.comp x π.contDiff.contDiffAt, fun j hj => ?_⟩
    exact (norm_iteratedFDeriv_comp_clm_le π (select_norm _ _) (YU 0).core.realDomain_open
      (solveFields_contDiffOn order) inside hj).trans (all j hj)

#print axioms common_segment

end Hilbert16.CleanRoom.Route.ScheduledRoots
