import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.BoxKernels.OrdinaryPresentation
import Hilbert16.TerminalModels.LiteralArithmetic
/-!
# Ordinary letters with literal transfer equations

An ordinary kernel on a ball determines a terminal letter. The argument graph
is cut down to the concentric half-radius ball, where the transfer is a
bounded analytic operation. The letter keeps one output coordinate and one
square margin for each kernel coordinate of the branch and of the admitted
argument slots. No primitive call is used.
Source: 10-terminal.tex:64–80,160–173; 11-counting.tex:315–430.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems
open Set Metric Filter
open scoped Topology

/-! ## Square margins of a ball -/

theorem mem_ball_iff_coordinate_square_margins {n : ℕ} (x c : Space n) (r : ℝ)
    (hr : 0 < r) :
    x ∈ ball c r ↔ ∀ j, 0 < r ^ 2 - (x j - c j) ^ 2 := by
  rw [mem_ball, dist_pi_lt_iff hr]
  constructor
  · intro h j
    have hj : dist (x j) (c j) < r := h j
    rw [Real.dist_eq] at hj
    have hs := (sq_lt_sq₀ (abs_nonneg (x j - c j)) hr.le).mpr hj
    have habs : |x j - c j| ^ 2 = (x j - c j) ^ 2 := sq_abs _
    nlinarith
  · intro h j
    have hs : (x j - c j) ^ 2 < r ^ 2 := by nlinarith [h j]
    have hj : |x j - c j| < r := by
      apply (sq_lt_sq₀ (abs_nonneg (x j - c j)) hr.le).mp
      simpa only [sq_abs] using hs
    simpa [Real.dist_eq] using hj

/-! ## Chart and extra coordinates of a letter -/

/-- The chart index `j` inside the parameter-endpoint-extra tuple. -/
def chartSlot {p aux : ℕ} (j : Fin (p + 4)) : Fin (p + (4 + aux)) :=
  finCongr (Nat.add_assoc p 4 aux) (Fin.castAdd aux j)

/-- An adjoined graph coordinate inside the parameter-endpoint-extra tuple. -/
def extraSlot {p aux : ℕ} (k : Fin aux) : Fin (p + (4 + aux)) :=
  Fin.natAdd p (Fin.natAdd 4 k)

/-- The parameter and endpoint blocks of a letter coordinate. -/
def chartPoint {p aux : ℕ} (z : Space (p + (4 + aux))) : Space (p + 4) :=
  fun j => z (chartSlot j)

theorem chartSlot_castAdd {p aux : ℕ} (i : Fin p) :
    chartSlot (aux := aux) (Fin.castAdd 4 i) = Fin.castAdd (4 + aux) i := by
  apply Fin.ext
  simp [chartSlot]

theorem chartSlot_natAdd {p aux : ℕ} (i : Fin 4) :
    chartSlot (aux := aux) (Fin.natAdd p i) = Fin.natAdd p (Fin.castAdd aux i) := by
  apply Fin.ext
  simp [chartSlot]

theorem chartPoint_nested_append {p aux : ℕ} (parameter : Space p) (endpoint : Space 4)
    (extra : Space aux) :
    chartPoint (Fin.append parameter (Fin.append endpoint extra)) =
      Fin.append parameter endpoint := by
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [chartPoint, chartSlot_castAdd, Fin.append_left]
  · intro i
    simp [chartPoint, chartSlot_natAdd, Fin.append_right, Fin.append_left]

theorem append_extraSlot {p aux : ℕ} (parameter : Space p) (endpoint : Space 4)
    (extra : Space aux) (k : Fin aux) :
    (Fin.append parameter (Fin.append endpoint extra)) (extraSlot k) = extra k := by
  simp [extraSlot, Fin.append_right]

theorem chartPoint_continuous {p aux : ℕ} :
    Continuous (chartPoint : Space (p + (4 + aux)) → Space (p + 4)) :=
  continuous_pi fun j => continuous_apply (chartSlot j)

/-! ## Embedding a chart expression into the letter coordinates -/

/-! ## Chart expressions analytic on the whole parameter space -/

/-- Branch and output of an ordinary chart, written without a primitive call
and regular at every parameter-endpoint point. -/
structure OrdinaryChartExpressions (p a : ℕ) where
  branchExpr : Fin a → EmptyTerminalExpression (p + 4)
  outputExpr : EmptyTerminalExpression (p + 4)
  branch_regular : ∀ x, ∀ j, (branchExpr j).RegularAt x
  output_regular : ∀ x, outputExpr.RegularAt x

namespace OrdinaryChartExpressions

variable {p a : ℕ}

def branch (E : OrdinaryChartExpressions p a) : Space (p + 4) → Space a :=
  fun x j => (E.branchExpr j).eval x

def output (E : OrdinaryChartExpressions p a) : Space (p + 4) → ℝ :=
  E.outputExpr.eval

theorem branch_analytic (E : OrdinaryChartExpressions p a) :
    AnalyticOnNhd ℝ E.branch univ := by
  intro x _
  refine AnalyticAt.pi fun j => ?_
  simpa [branch] using TerminalExpression.analyticAt_eval (E.branchExpr j) (E.branch_regular x j)

theorem output_analytic (E : OrdinaryChartExpressions p a) :
    AnalyticOnNhd ℝ E.output univ := by
  intro x _
  exact TerminalExpression.analyticAt_eval E.outputExpr (E.output_regular x)

theorem branch_continuousOn (E : OrdinaryChartExpressions p a) :
    ContinuousOn E.branch univ :=
  E.branch_analytic.continuousOn

end OrdinaryChartExpressions

/-- Parameter-endpoint points whose branch lands in the half-radius ball. -/
def ordinaryInnerBase {p a : ℕ} (E : OrdinaryChartExpressions p a) (center : Space a)
    (ρ : ℝ) : Set (Space (p + 4)) :=
  argumentBall univ E.branch center (ρ / 2)

theorem mem_ordinaryInnerBase_iff {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) (x : Space (p + 4)) :
    x ∈ ordinaryInnerBase E center ρ ↔ E.branch x ∈ ball center (ρ / 2) := by
  constructor
  · intro hx
    exact hx.2
  · intro hx
    exact ⟨mem_univ x, hx⟩

theorem ordinaryInnerBase_open {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) : IsOpen (ordinaryInnerBase E center ρ) :=
  isOpen_argumentBall isOpen_univ E.branch_continuousOn

theorem branch_on_innerBase {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) :
    AnalyticOnNhd ℝ E.branch (ordinaryInnerBase E center ρ) :=
  E.branch_analytic.mono fun _ _ => mem_univ _

/-- The ordinary argument graph on the half-radius preimage. -/
def ordinaryArgumentGraph {p a : ℕ} (E : OrdinaryChartExpressions p a) (center : Space a)
    (ρ : ℝ) : RegularGraph (p + 4) a :=
  explicitArgumentGraph (ordinaryInnerBase E center ρ) (ordinaryInnerBase_open E center ρ)
    E.branch (branch_on_innerBase E center ρ)

def ordinaryArgumentSlot (a : ℕ) : Fin a ↪ Fin (a + 1) where
  toFun := Fin.castAdd 1
  inj' := by
    intro i j h
    apply Fin.ext
    simpa using congrArg (fun k : Fin (a + 1) => (k : ℕ)) h

def ordinaryOutputSlot (a : ℕ) : Fin (a + 1) := Fin.last a

@[simp] theorem ordinaryArgumentSlot_apply (a : ℕ) (j : Fin a) :
    ordinaryArgumentSlot a j = Fin.castAdd 1 j := rfl

@[simp] theorem ordinaryOutputSlot_eq (a : ℕ) : ordinaryOutputSlot a = Fin.last a := rfl

/-- The half-radius presentation of an ordinary kernel. -/
def ordinaryInnerPresentation {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (E : OrdinaryChartExpressions p a) :
    TerminalPresentation (p + 4) a where
  kernel := K
  arguments := ordinaryArgumentGraph E center ρ
  argument_admissible := by
    intro x hx
    rw [hdom]
    have hle : ρ / 2 ≤ ρ := by linarith
    exact ball_subset_ball hle ((mem_ordinaryInnerBase_iff E center ρ x).mp hx)
  outputCoordinate := E.output
  output_analytic := E.output_analytic.mono fun _ _ => mem_univ _
  physicalMismatch := E.output - fun x => K.transfer (E.branch x)
  mismatch_analytic := by
    have htransfer : AnalyticOnNhd ℝ K.transfer (ball center ρ) := by
      rw [← hdom]
      exact K.transfer_analytic
    have hcomp : AnalyticOnNhd ℝ (fun x => K.transfer (E.branch x))
        (ordinaryInnerBase E center ρ) := by
      simpa only [Function.comp_def] using
        htransfer.comp (branch_on_innerBase E center ρ) fun x hx => by
          have hle : ρ / 2 ≤ ρ := by linarith
          exact ball_subset_ball hle ((mem_ordinaryInnerBase_iff E center ρ x).mp hx)
    simpa [ordinaryArgumentGraph, explicitArgumentGraph] using
      (E.output_analytic.mono fun _ _ => mem_univ _).sub hcomp
  tied_identity := by
    intro x hx
    simp [Pi.sub_apply, ordinaryArgumentGraph, explicitArgumentGraph]

@[simp] theorem ordinaryInnerPresentation_kernel {p a : ℕ} (K : ScalarKernel a)
    (center : Space a) (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ)
    (E : OrdinaryChartExpressions p a) :
    (ordinaryInnerPresentation K center ρ hρ hdom E).kernel = K := rfl

@[simp] theorem ordinaryInnerPresentation_branch {p a : ℕ} (K : ScalarKernel a)
    (center : Space a) (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ)
    (E : OrdinaryChartExpressions p a) :
    (ordinaryInnerPresentation K center ρ hρ hdom E).arguments.branch = E.branch := rfl

@[simp] theorem ordinaryInnerPresentation_output {p a : ℕ} (K : ScalarKernel a)
    (center : Space a) (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ)
    (E : OrdinaryChartExpressions p a) :
    (ordinaryInnerPresentation K center ρ hρ hdom E).outputCoordinate = E.output := rfl

/-! ## Literal equations and square margins -/

def squareMarginExpr {D : ℕ} (coord : EmptyTerminalExpression D) (c r : ℝ) :
    EmptyTerminalExpression D :=
  Literal.sub (.constant (r ^ 2)) (Literal.pow (Literal.sub coord (.constant c)) 2)

theorem squareMarginExpr_eval {D : ℕ} (coord : EmptyTerminalExpression D) (c r : ℝ)
    (z : Space D) :
    (squareMarginExpr coord c r).eval z = r ^ 2 - (coord.eval z - c) ^ 2 := by
  simp only [squareMarginExpr, Literal.eval_sub, Literal.eval_pow, TerminalExpression.eval,
    sub_eq_add_neg]

theorem squareMarginExpr_regular {D : ℕ} (coord : EmptyTerminalExpression D) (c r : ℝ)
    (z : Space D) (h : coord.RegularAt z) : (squareMarginExpr coord c r).RegularAt z := by
  rw [squareMarginExpr, Literal.regular_sub]
  refine ⟨trivial, Literal.regular_pow _ 2 z ?_⟩
  rw [Literal.regular_sub]
  exact ⟨h, by simp [TerminalExpression.RegularAt]⟩

end Hilbert16.BoxKernels
