import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.ImplicitCompare
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolvePoint
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.ImplicitRoots.ImplicitBounds
/-! # The two roots of a replayed solve at one lifted source point

At a lifted source point, the lifted root and the center root read through
the selection are close with all their derivatives, when the lifted slot
fields and the selected center slot fields are close at the graph point of
the lifted root and at the graph point of the center root, and the center
fields have bounded jets on a convex set holding both graph points.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- The lifted equation is the lifted fields at the graph input. -/
theorem solution_equation_append (J : Stage.Solution YW idxW readyW regW) (y : Space (NW + KW))
    (x : Space q) :
    J.1.problem.equation (Fin.append y x) =
      solveFields YW idxW readyW regW (realOrdinaryGraphInput y x) := by
  rw [J.1.actual_equation]
  funext l
  rw [RealSquarePacketSystem.equation_append]
  rfl

/-- The two roots of a replayed solve are close with their derivatives at a
lifted source point. -/
theorem solve_roots_close_at (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k : ℕ} (hk : 1 ≤ k) {y : Space (NW + KW)} (hyW : y ∈ JW.1.problem.sourceDomain)
    (hyU : select σ τF y ∈ JU.1.problem.sourceDomain)
    (hx : JU.2.1.value (select σ τF y) ∈ closedBall JW.1.problem.root JW.1.problem.radius)
    {S : Set (Space ((NW + q) + KW))} (hS : Convex ℝ S)
    (h₁ : realOrdinaryGraphInput y (JW.2.1.value y) ∈ S)
    (h₂ : realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) ∈ S)
    {M ε₀ β : ℝ} (hM : 0 ≤ M) (hε₀ : 0 ≤ ε₀) (hβ0 : 0 ≤ β)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ (k + 1)
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
    (bound : ∀ z ∈ S, ∀ j, 1 ≤ j → j ≤ k + 1 →
      ‖iteratedFDeriv ℝ j (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z‖ ≤
        M)
    (hcW : ContDiffAt ℝ k (solveFields YW idxW readyW regW)
      (realOrdinaryGraphInput y (JW.2.1.value y)))
    (leaf : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z -
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
        (realOrdinaryGraphInput y (JW.2.1.value y))‖ ≤ ε₀)
    (leaf₂ : ‖solveFields YW idxW readyW regW (realOrdinaryGraphInput y (JU.2.1.value
      (select σ τF y))) - solveFields YU idx readyU regU (select (passiveSigma σ q) τF
        (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))))‖ ≤ ε₀)
    (hβW : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j JW.2.1.value y‖ ≤ β)
    (hβU : ∀ j, 1 ≤ j → j < k →
      ‖iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y‖ ≤ β) :
    let δ := 2 * ‖JW.1.problem.linearization.symm.toContinuousLinearMap‖ * ε₀
    let K := 2 * max ‖JW.1.problem.linearization.symm.toContinuousLinearMap‖
      ‖JU.1.problem.linearization.symm.toContinuousLinearMap‖
    ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ ≤ δ ∧
      ∀ j, 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j JW.2.1.value y - iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y‖ ≤
          diffSeq M K ‖graphSource NW KW q‖ ‖graphUnknown NW KW q‖ β j *
            (ε₀ + M * (‖graphUnknown NW KW q‖ * δ)) := by
  intro δ K
  have hδ0 : 0 ≤ δ := mul_nonneg (by positivity) hε₀
  -- the distance of the roots
  have zeroU : solveFields YU idx readyU regU (select (passiveSigma σ q) τF
      (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) = 0 := by
    rw [select_graphInput]
    have e := JU.2.1.equation _ hyU
    rw [solution_equation_append] at e
    exact e
  have dist : ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ ≤ δ := by
    have e := branch_dist_le_of_zero JW.2.1 hyW hx
      (G := fun z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF
        (graphInsert NW KW q z)))
      (by simp only [graphInsert_append]; exact zeroU)
    rw [solution_equation_append, graphInsert_append] at e
    refine e.trans ?_
    exact mul_le_mul_of_nonneg_left leaf₂ (by positivity)
  refine ⟨dist, ?_⟩
  -- the two graphs
  let G₁ := solutionGraph JW k hk
  let G₂ := selectGraph JU k hk σ τF
  have hp₁ : G₁.point y = realOrdinaryGraphInput y (JW.2.1.value y) := graphSource_add _ _
  have hp₂ : G₂.point y = realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) :=
    graphSource_add _ _
  have hK0 : 0 ≤ K := mul_nonneg zero_le_two (le_max_of_le_left (norm_nonneg _))
  have hJ₁ : ‖(G₁.jacobian y).symm.toContinuousLinearMap‖ ≤ K :=
    (JW.2.1.inverse_bound y hyW).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
  have hJ₂ : ‖(G₂.jacobian y).symm.toContinuousLinearMap‖ ≤ K :=
    (JU.2.1.inverse_bound _ hyU).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have gap : ‖G₁.point y - G₂.point y‖ ≤ ‖graphUnknown NW KW q‖ * δ := by
    have e : G₁.point y - G₂.point y =
        graphUnknown NW KW q (JW.2.1.value y - JU.2.1.value (select σ τF y)) := by
      show graphSource NW KW q y + graphUnknown NW KW q (JW.2.1.value y) -
        (graphSource NW KW q y + graphUnknown NW KW q (JU.2.1.value (select σ τF y))) = _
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

#print axioms solution_equation_append
#print axioms solve_roots_close_at

end Hilbert16.CleanRoom
