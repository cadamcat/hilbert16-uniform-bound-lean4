import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootControls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMaps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTwoMaps
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.Square
/-! # The actual graph inputs at a matched pair of solves -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route.ScheduledRoots

open Filter Set Metric Hilbert16.ImplicitRoots Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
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

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (names : R.Names used) {B : ℕ → ℕ} {budget : ℕ}

/-- The comparison of all graph input positions, including
the solved unknowns, at the same independent arguments.
Source: `05-elimination.tex:319–337,474–506,528–556`. -/
theorem input_error (ops : R.Operands B budget used) {order target : ℕ}
    (le : (order + 1) + (target + 1) ≤ budget)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    {reg : Stage.Regular YW (names.slot ∘ idx)}
    (JW : ScheduledPreparedRegularStep (Stage.system YW (names.slot ∘ idx) HW.solverReady reg) YW BW)
    (σ : Fin NU → Fin NW) (keep : ∀ i, R.ordinary i = passiveSigma σ q i)
    (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = JU.clock ∘ t) :
    let τ : Fin KU → Fin KW := R.free
    let J := (HW.implicit (names.slot ∘ idx) HW.solverReady reg JW).endpoint
    ∀ i, J.Compares R.width order target
      (fun x => (JW.scalarMap 0).map x i)
      (fun x => realOrdinaryGraphInput x (JU.branch.value (select σ τ x)) i) := by
  intro τ J i
  have good : J.NoCut := uncut HW JW R.uncut
  obtain ⟨C, hC, bound⟩ :=
    root_error names ops (Nat.succ_pos order) le JU JW σ keep t ht clock
  obtain ⟨_, _, control⟩ := branch_controls R JU JW σ keep t ht clock order
  let g := JU.branch.value ∘ select σ τ
  let K := ‖graphUnknown NW KW q‖ * C + 1
  have hK : 0 < K := by unfold K; positivity
  intro s z p near hs power
  apply near.nearIn hs good R.positive power hK
  · have smooth := (maps R JU JW σ keep t ht clock).smooth
    filter_upwards [smooth] with x h
    exact ⟨contDiffAt_pi.mp h.1.contDiffAt i, contDiffAt_pi.mp h.2.contDiffAt i⟩
  · filter_upwards [bound, control] with x jets on j hj
    have old : ContDiffAt ℝ j g x :=
      (JU.branch.analytic _ on.2.1).contDiffAt.comp x (select σ τ).contDiff.contDiffAt
    have diff : ContDiffAt ℝ j (fun y => JW.branch.value y - g y) x :=
      (JW.branch.analytic _ on.1).contDiffAt.sub old
    refine (graph_maps_sub_jets (β := JW.branch.value) (β' := g) diff i).trans ?_
    have h := mul_le_mul_of_nonneg_left (jets j (Nat.le_succ_of_le hj)) (norm_nonneg (graphUnknown NW KW q))
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (Real.exp_pos _).le _))

#print axioms input_error

end Hilbert16.CleanRoom.Route.ScheduledRoots
