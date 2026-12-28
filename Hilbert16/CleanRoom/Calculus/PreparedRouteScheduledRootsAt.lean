import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ImplicitCompare
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolvePoint
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.ImplicitRoots.ImplicitBounds
/-! # The root jets of two matched regular equations -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRoots

open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

section Solution

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

variable {B : PacketRegimeWitness (Y 0).core}

/-- The branch of a solve as an implicit graph of its slot fields. -/
def solutionGraph (J : ScheduledPreparedRegularStep (Stage.system Y indices ready reg) Y B) (order : ℕ) (ho : 1 ≤ order) :
    ImplicitGraph (Space (n + k)) (Space q) (Space ((n + q) + k)) :=
  branchGraph J.branch (graphSource n k q) (graphUnknown n k q) (solveFields Y indices ready reg)
    (Y 0).core.realDomain (Y 0).core.realDomain_open order ho (solveFields_contDiffOn order)
    (fun y x => by
      rw [J.room.actual_equation]
      funext l
      rw [RealSquarePacketSystem.equation_append, graphSource_add]
      rfl)
    (fun y hy => by
      rw [graphSource_add]
      exact J.room.context_room y hy _ (J.room.root_room J.branch hy))

end Solution

section Replay

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}

variable {BU : PacketRegimeWitness (YU 0).core}

/-- The center solve read through the selection, as an implicit graph on
the lifted source with the linear parts of the lifted solve. -/
def selectGraph (J : ScheduledPreparedRegularStep (Stage.system YU idx readyU regU) YU BU) (order : ℕ) (ho : 1 ≤ order)
    {NW KW : ℕ} (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) :
    ImplicitGraph (Space (NW + KW)) (Space q) (Space ((NW + q) + KW)) :=
  pullGraph (solutionGraph J order ho) ho (select σ τF) (select (passiveSigma σ q) τF)
    (graphSource NW KW q) (graphUnknown NW KW q) (select_graphSource σ τF)
    (select_graphUnknown σ τF)

end Replay

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

variable {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

/-- The lifted equation is the lifted fields at the graph input. -/
theorem solution_equation_append (J : ScheduledPreparedRegularStep (Stage.system YW idxW readyW regW) YW BW) (y : Space (NW + KW))
    (x : Space q) :
    J.room.problem.equation (Fin.append y x) =
      solveFields YW idxW readyW regW (realOrdinaryGraphInput y x) := by
  rw [J.room.actual_equation]
  funext l
  rw [RealSquarePacketSystem.equation_append]
  rfl

/-- At the lifted root use the residual in the old equation.
Only the field error at that root is needed. The old field jets
between the two roots control the shift of the evaluation point.
Source: `05-elimination.tex:319–332,490–556`. -/
theorem compare_at (JW : ScheduledPreparedRegularStep (Stage.system YW idxW readyW regW) YW BW)
    (JU : ScheduledPreparedRegularStep (Stage.system YU idx readyU regU) YU BU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k : ℕ} (hk : 1 ≤ k) {y : Space (NW + KW)} (hyW : y ∈ JW.room.problem.sourceDomain)
    (hyU : select σ τF y ∈ JU.room.problem.sourceDomain)
    (hx : JW.branch.value y ∈ closedBall JU.room.problem.root JU.room.problem.radius)
    {S : Set (Space ((NW + q) + KW))} (hS : Convex ℝ S)
    (h₁ : realOrdinaryGraphInput y (JW.branch.value y) ∈ S)
    (h₂ : realOrdinaryGraphInput y (JU.branch.value (select σ τF y)) ∈ S)
    {M ε₀ β : ℝ} (hM : 0 ≤ M) (hε₀ : 0 ≤ ε₀) (hβ0 : 0 ≤ β)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ (k + 1)
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
    (bound : ∀ z ∈ S, ∀ j, 1 ≤ j → j ≤ k + 1 →
      ‖iteratedFDeriv ℝ j (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z‖ ≤
        M)
    (hcW : ContDiffAt ℝ k (solveFields YW idxW readyW regW)
      (realOrdinaryGraphInput y (JW.branch.value y)))
    (leaf : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z -
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
        (realOrdinaryGraphInput y (JW.branch.value y))‖ ≤ ε₀)
    (hβW : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j JW.branch.value y‖ ≤ β)
    (hβU : ∀ j, 1 ≤ j → j < k →
      ‖iteratedFDeriv ℝ j (JU.branch.value ∘ select σ τF) y‖ ≤ β) :
    let δ := 2 * ‖JU.room.problem.linearization.symm.toContinuousLinearMap‖ * ε₀
    let K := 2 * max ‖JW.room.problem.linearization.symm.toContinuousLinearMap‖
      ‖JU.room.problem.linearization.symm.toContinuousLinearMap‖
    ‖JU.branch.value (select σ τF y) - JW.branch.value y‖ ≤ δ ∧
      ∀ j, 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j JW.branch.value y - iteratedFDeriv ℝ j (JU.branch.value ∘ select σ τF) y‖ ≤
          diffSeq M K ‖graphSource NW KW q‖ ‖graphUnknown NW KW q‖ β j *
            (ε₀ + M * (‖graphUnknown NW KW q‖ * δ)) := by
  intro δ K
  have hδ0 : 0 ≤ δ := mul_nonneg (by positivity) hε₀
  have zeroW : solveFields YW idxW readyW regW (realOrdinaryGraphInput y (JW.branch.value y)) = 0 := by
    have e := JW.branch.equation _ hyW
    rw [solution_equation_append] at e
    exact e
  have dist : ‖JU.branch.value (select σ τF y) - JW.branch.value y‖ ≤ δ := by
    rw [norm_sub_rev]
    have e := branch_dist_le_of_zero JU.branch hyU hx (G := fun _ => 0) rfl
    rw [solution_equation_append, ← select_graphInput] at e
    refine e.trans ?_
    have residual := leaf 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, zeroW, norm_sub_rev] at residual
    exact mul_le_mul_of_nonneg_left residual (by positivity)
  refine ⟨dist, ?_⟩
  -- the two graphs
  let G₁ := solutionGraph JW k hk
  let G₂ := selectGraph JU k hk σ τF
  have hp₁ : G₁.point y = realOrdinaryGraphInput y (JW.branch.value y) := graphSource_add _ _
  have hp₂ : G₂.point y = realOrdinaryGraphInput y (JU.branch.value (select σ τF y)) :=
    graphSource_add _ _
  have hK0 : 0 ≤ K := mul_nonneg zero_le_two (le_max_of_le_left (norm_nonneg _))
  have hJ₁ : ‖(G₁.jacobian y).symm.toContinuousLinearMap‖ ≤ K :=
    (JW.branch.inverse_bound y hyW).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
  have hJ₂ : ‖(G₂.jacobian y).symm.toContinuousLinearMap‖ ≤ K :=
    (JU.branch.inverse_bound _ hyU).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have gap : ‖G₁.point y - G₂.point y‖ ≤ ‖graphUnknown NW KW q‖ * δ := by
    have e : G₁.point y - G₂.point y =
        graphUnknown NW KW q (JW.branch.value y - JU.branch.value (select σ τF y)) := by
      show graphSource NW KW q y + graphUnknown NW KW q (JW.branch.value y) -
        (graphSource NW KW q y + graphUnknown NW KW q (JU.branch.value (select σ τF y))) = _
      rw [map_sub]
      abel
    rw [e]
    refine ((graphUnknown NW KW q).le_opNorm _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left dist (norm_nonneg _)
  have hdiff : ∀ j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j G₁.F (G₁.point y) - iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤
        ε₀ + M * (‖graphUnknown NW KW q‖ * δ) := by
    intro j hj1 hjk
    have e := norm_iteratedFDeriv_sub_two_points (F₁ := G₁.F) (F₂ := G₂.F) hS (j := j)
      (p₁ := G₁.point y) (p₂ := G₂.point y) (M := M) (ε₀ := ε₀)
      (fun z hz => (smooth z hz).of_le (by exact_mod_cast Nat.succ_le_succ hjk))
      (fun z hz => bound z hz (j + 1) (by omega) (by omega)) (by rw [hp₁]; exact h₁)
      (by rw [hp₂]; exact h₂) (by rw [hp₁]; exact hcW.of_le (by exact_mod_cast hjk))
      (by rw [hp₁]; exact leaf j hjk)
    exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left gap hM))
  have hF : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j G₂.F (G₂.point y)‖ ≤ M := by
    intro j hj1 hjk
    rw [hp₂]
    exact bound _ h₂ j hj1 (by omega)
  exact implicitGraph_compare_at G₁ G₂ rfl rfl hyW hyU hM hK0
    (add_nonneg hε₀ (mul_nonneg hM (mul_nonneg (norm_nonneg _) hδ0))) le_rfl le_rfl hβ0 (order := k) le_rfl le_rfl hJ₁ hJ₂ hF hdiff hβW hβU

#print axioms solutionGraph
#print axioms selectGraph
#print axioms solution_equation_append
#print axioms compare_at

end Hilbert16.CleanRoom.Route.ScheduledRoots
