import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootsAt
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ImplicitCompare
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # A single comparison constant for all the requested derivative orders -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRoots

open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

variable {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

/-- The derivative comparison and the undifferentiated residual
bound have the same linear dependence on the field error.
Source: `05-elimination.tex:319–332,490–556`. -/
theorem difference_bound (JW : ScheduledPreparedRegularStep (Stage.system YW idxW readyW regW) YW BW)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx readyU regU) YU BU)
    (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k : ℕ} (hk : 1 ≤ k) {M β : ℝ} (hM : 0 ≤ M) (hβ0 : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : Space (NW + KW)}, y ∈ JW.room.problem.sourceDomain →
      select σ τF y ∈ JU.room.problem.sourceDomain →
      JW.branch.value y ∈ closedBall JU.room.problem.root JU.room.problem.radius →
      ∀ {S : Set (Space ((NW + q) + KW))}, Convex ℝ S →
      realOrdinaryGraphInput y (JW.branch.value y) ∈ S →
      realOrdinaryGraphInput y (JU.branch.value (select σ τF y)) ∈ S →
      ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ z ∈ S, ContDiffAt ℝ (k + 1) (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z ∧
        ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z‖ ≤ M) →
      ContDiffAt ℝ k (solveFields YW idxW readyW regW) (realOrdinaryGraphInput y (JW.branch.value y)) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z -
        (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
          (realOrdinaryGraphInput y (JW.branch.value y))‖ ≤ ε) →
      (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j JW.branch.value y‖ ≤ β ∧
        ‖iteratedFDeriv ℝ j (JU.branch.value ∘ select σ τF) y‖ ≤ β) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun x => JW.branch.value x -
        (JU.branch.value ∘ select σ τF) x) y‖ ≤ C * ε := by
  let L := 2 * ‖JU.room.problem.linearization.symm.toContinuousLinearMap‖
  let K := 2 * max ‖JW.room.problem.linearization.symm.toContinuousLinearMap‖
    ‖JU.room.problem.linearization.symm.toContinuousLinearMap‖
  let a := ‖graphSource NW KW q‖
  let b := ‖graphUnknown NW KW q‖
  let c := 1 + M * (b * L)
  let d := diffSeq M K a b β
  have hc : 0 ≤ c := by unfold c b L; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hd : 0 ≤ d k := diffSeq_nonneg _ _ _ _ _ _
  refine ⟨L + d k * c + 1, by positivity, ?_⟩
  intro y hw hu hx S convex h₁ h₂ ε pos smooth fresh leaf bounds j hj
  obtain ⟨gap, jets⟩ := compare_at JW JU σ τF hk hw hu hx convex h₁ h₂ hM pos hβ0
    (fun z hz => (smooth z hz).1) (fun z hz l _ => (smooth z hz).2 l) fresh leaf
    (fun l h hl => (bounds l h hl.le).1) (fun l h hl => (bounds l h hl.le).2)
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rw [norm_iteratedFDeriv_zero, norm_sub_rev]
    exact gap.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (mul_nonneg hd hc)).trans (le_add_of_nonneg_right zero_le_one)) pos)
  · have right : ContDiffAt ℝ j (JU.branch.value ∘ select σ τF) y :=
      (JU.branch.analytic _ hu).contDiffAt.comp y (select σ τF).contDiff.contDiffAt
    have eq : iteratedFDeriv ℝ j (fun x => JW.branch.value x - (JU.branch.value ∘ select σ τF) x) y =
        iteratedFDeriv ℝ j JW.branch.value y - iteratedFDeriv ℝ j (JU.branch.value ∘ select σ τF) y :=
      iteratedFDeriv_sub_apply (JW.branch.analytic _ hw).contDiffAt right
    rw [eq]
    refine (jets j hj' hj).trans ?_
    change d j * (ε + M * (b * (L * ε))) ≤ _
    rw [show ε + M * (b * (L * ε)) = c * ε from by unfold c; ring, ← mul_assoc]
    have mono : d j ≤ d k := diffSeq_mono _ _ _ _ _ hj
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right mono hc).trans
      ((le_add_of_nonneg_left hL).trans (le_add_of_nonneg_right zero_le_one))) pos

#print axioms difference_bound

end Hilbert16.CleanRoom.Route.ScheduledRoots
