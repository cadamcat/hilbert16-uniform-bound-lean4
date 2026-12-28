import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootControls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootDifference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootError
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSegment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.Square
/-! # The common differentiated error of two matched roots -/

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

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (names : R.Names used) {B : ℕ → ℕ} {budget : ℕ}

/-- The comparison is made at the exact graph input and therefore
uses the width at the current solved background. One spare power
turns the comparison at all selected sequences into a uniform error
bound on the ordinary product, before taking the implicit derivatives.
Source: `05-elimination.tex:319–337,474–506,528–556`. -/
theorem root_error (ops : R.Operands B budget used) {order target : ℕ}
    (ho : 1 ≤ order) (le : order + (target + 1) ≤ budget)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
    {reg : Stage.Regular YW (names.slot ∘ idx)}
    (JW : ScheduledPreparedRegularStep (Stage.system YW (names.slot ∘ idx) HW.solverReady reg) YW BW)
    (σ : Fin NU → Fin NW) (keep : ∀ i, R.ordinary i = passiveSigma σ q i)
    (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = JU.clock ∘ t) :
    let τ : Fin KU → Fin KW := R.free
    let J := (HW.implicit (names.slot ∘ idx) HW.solverReady reg JW).endpoint
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in J.sourceFilter, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (fun x => JW.branch.value x -
        (JU.branch.value ∘ select σ τ) x) y‖ ≤ C * monomialValue J.field R.width y ^ target := by
  intro τ J
  obtain ⟨M, hM, segment⟩ := common_segment R JU JW σ keep t ht clock (order+1)
  obtain ⟨β, hβ, control⟩ := branch_controls R JU JW σ keep t ht clock order
  obtain ⟨C, hC, bound⟩ := difference_bound JW JU σ τ ho hM hβ
  have inputs := (sends HW JW R.uncut).tendsto_source JW.strict
  have fields := inputs.eventually (field_error names ops le idx regU reg)
  have same : R.input = select (passiveSigma σ q) τ := by
    have eq : (R.ordinary : Fin (NU+q) → Fin (NW+q)) = passiveSigma σ q := funext keep
    unfold ScheduledReplayPair.input
    rw [eq]
    rfl
  have good : J.NoCut := uncut HW JW R.uncut
  refine ⟨C, hC, ?_⟩
  filter_upwards [segment, control, fields, good.source_inside] with y on h eq inside
  obtain ⟨V, convex, first, last, smooth⟩ := on
  obtain ⟨hw, hu, ball, jets⟩ := h
  have current : J.field.scale y = (YW 0).scale ((JW.scalarMap 0).map y) :=
    funext fun i => (JW.scalarMap 0).current_scale _ inside i
  have width : monomialValue J.field R.width y = monomialValue (YW 0) R.width ((JW.scalarMap 0).map y) :=
    congrArg (fun z : Space MW => Real.exp (-(∑ j, R.width j * z j))) current
  intro j hj
  rw [width]
  rw [same] at eq
  exact bound hw hu ball convex first last (pow_nonneg (Real.exp_pos _).le _) smooth eq.1 eq.2 jets j hj

#print axioms root_error

end Hilbert16.CleanRoom.Route.ScheduledRoots
