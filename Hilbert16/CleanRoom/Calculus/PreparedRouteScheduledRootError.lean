import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRegular
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The real field error at every common independent input -/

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

/-- The scalar comparisons of the equation slots bound the full
vector field error, before any substitution for the unknown.
Source: `05-elimination.tex:319–332,474–489`. -/
theorem field_error (ops : R.Operands B budget used) {order target : ℕ}
    (le : order + (target + 1) ≤ budget)
    (idx : Fin q → Fin (dU+1)) (reg : Stage.Regular YU idx)
    (reg' : Stage.Regular YW (names.slot ∘ idx)) :
    let U := solveFields YU idx HU.solverReady reg
    let W := solveFields YW (names.slot ∘ idx) HW.solverReady reg'
    ∀ᶠ z in HW.endpoint.sourceFilter,
      ContDiffAt ℝ order W z ∧ ∀ j ≤ order,
        ‖iteratedFDeriv ℝ j (fun x => W x - U (R.input x)) z‖ ≤ monomialValue (YW 0) R.width z ^ target := by
  intro U W
  have each (i : Fin q) : ∀ᶠ z in HW.endpoint.sourceFilter, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (fun x => (YW (names.slot (idx i))).value x -
        (YU (idx i)).value (R.input x)) z‖ ≤ monomialValue (YW 0) R.width z ^ target := by
    have close := ((ops.2.2 order (target+1) le).1 (idx i)).1
    erw [names.agrees (idx i)] at close
    exact (close.source_bound R.uncut R.positive).mono fun _ h => h.2.2
  have old := (R.maps.tendsto_source R.strict).eventually R.center.source_inside
  filter_upwards [R.uncut.source_inside, old, eventually_all.mpr each] with z hnew hold error
  have fresh (j : ℕ) : ContDiffAt ℝ j W z :=
    (solveFields_contDiffOn j).contDiffAt ((YW 0).core.realDomain_open.mem_nhds hnew)
  have prior (j : ℕ) : ContDiffAt ℝ j U (R.input z) :=
    (solveFields_contDiffOn j).contDiffAt ((YU 0).core.realDomain_open.mem_nhds hold)
  refine ⟨fresh order, fun j hj => ?_⟩
  have smooth : ContDiffAt ℝ j (fun x => W x - U (R.input x)) z :=
    (fresh j).sub ((prior j).comp z R.input.contDiff.contDiffAt)
  refine norm_iteratedFDeriv_pi_le smooth (pow_nonneg (Real.exp_pos _).le _) fun i => ?_
  have eq : (fun x => (W x - U (R.input x)) i) =ᶠ[𝓝 z]
      fun x => (YW (names.slot (idx i))).value x - (YU (idx i)).value (R.input x) := by
    filter_upwards [(YW 0).core.realDomain_open.mem_nhds hnew,
      ((YU 0).core.realDomain_open.preimage R.input.continuous).mem_nhds hold] with x hx hx'
    exact congrArg₂ (· - ·) (solveFields_eq hx i) (solveFields_eq hx' i)
  refine (congrArg norm (eq.iteratedFDeriv ℝ j).eq_of_nhds).le.trans ?_
  exact error i j hj

#print axioms field_error

end Hilbert16.CleanRoom.Route.ScheduledRoots
