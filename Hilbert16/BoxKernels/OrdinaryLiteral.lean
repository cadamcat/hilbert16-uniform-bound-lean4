import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.ExplicitGraph
import Hilbert16.BoxKernels.OrdinaryPresentation
import Hilbert16.BoxKernels.OrdinaryTransfer
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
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

theorem chartPoint_eq {p aux : ℕ} (z : Space (p + (4 + aux))) :
    (fun j => z (chartSlot j)) = chartPoint z := rfl

theorem castAdd_one_castSucc {n : ℕ} (j : Fin n) : Fin.castAdd 1 j = j.castSucc := rfl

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

/-- The kernel-argument slots carried by the extra block. -/
def slotMap {p a : ℕ} (z : Space (p + (4 + (a + 1)))) : Space a :=
  fun j => z (extraSlot (Fin.castAdd 1 j))

theorem slotMap_continuous {p a : ℕ} :
    Continuous (slotMap : Space (p + (4 + (a + 1))) → Space a) :=
  continuous_pi fun j => continuous_apply (extraSlot (Fin.castAdd 1 j))

theorem slotMap_nested_append {p a : ℕ} (parameter : Space p) (endpoint : Space 4)
    (extra : Space (a + 1)) :
    slotMap (Fin.append parameter (Fin.append endpoint extra)) =
      fun j => extra (Fin.castAdd 1 j) := by
  funext j
  simp [slotMap, append_extraSlot]

/-! ## Embedding a chart expression into the letter coordinates -/

/-- Push a chart coefficient forward along an index map, summing collisions. -/
def slotPush {D E : ℕ} (slot : Fin D → Fin E) (coeff : Space D) : Space E :=
  fun k => ∑ j ∈ Finset.univ.filter (fun j => slot j = k), coeff j

theorem sum_slotPush {D E : ℕ} (slot : Fin D → Fin E) (coeff : Space D) (x : Space E) :
    ∑ k : Fin E, slotPush slot coeff k * x k = ∑ j : Fin D, coeff j * x (slot j) := by
  classical
  unfold slotPush
  simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_ite_eq, Finset.mem_univ]

/-- Rename the coordinates of a terminal expression that makes no primitive call. -/
def literalMap {D E : ℕ} (slot : Fin D → Fin E) :
    EmptyTerminalExpression D → EmptyTerminalExpression E
  | .constant c => .constant c
  | .coordinate j => .coordinate (slot j)
  | .primitive j _ => Fin.elim0 j
  | .affineExponential c coeff => .affineExponential c (slotPush slot coeff)
  | .rationalPower j q => .rationalPower (slot j) q
  | .add f g => .add (literalMap slot f) (literalMap slot g)
  | .mul f g => .mul (literalMap slot f) (literalMap slot g)
  | .inv f => .inv (literalMap slot f)
  | .analytic a op args => .analytic a op fun j => literalMap slot (args j)

theorem literalMap_eval {D E : ℕ} (slot : Fin D → Fin E) (e : EmptyTerminalExpression D)
    (x : Space E) :
    (literalMap slot e).eval x = e.eval (fun j => x (slot j)) := by
  induction e with
  | constant c => simp [literalMap, TerminalExpression.eval]
  | coordinate j => simp [literalMap, TerminalExpression.eval]
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff =>
      simp only [literalMap, TerminalExpression.eval]
      exact congrArg (fun t => Real.exp (c + t)) (sum_slotPush slot coeff x)
  | rationalPower j q => simp [literalMap, TerminalExpression.eval]
  | add f g ihf ihg => simp [literalMap, TerminalExpression.eval, ihf, ihg]
  | mul f g ihf ihg => simp [literalMap, TerminalExpression.eval, ihf, ihg]
  | inv f ih => simp [literalMap, TerminalExpression.eval, ih]
  | analytic a op args ih =>
      simp only [literalMap, TerminalExpression.eval]
      congr 1
      funext j
      exact ih j

theorem literalMap_regular {D E : ℕ} (slot : Fin D → Fin E) (e : EmptyTerminalExpression D)
    (x : Space E) :
    (literalMap slot e).RegularAt x ↔ e.RegularAt (fun j => x (slot j)) := by
  induction e with
  | constant c => simp [literalMap, TerminalExpression.RegularAt]
  | coordinate j => simp [literalMap, TerminalExpression.RegularAt]
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff => simp [literalMap, TerminalExpression.RegularAt]
  | rationalPower j q => simp [literalMap, TerminalExpression.RegularAt]
  | add f g ihf ihg => simp [literalMap, TerminalExpression.RegularAt, ihf, ihg]
  | mul f g ihf ihg => simp [literalMap, TerminalExpression.RegularAt, ihf, ihg]
  | inv f ih => simp [literalMap, TerminalExpression.RegularAt, literalMap_eval, ih]
  | analytic a op args ih =>
      simp only [literalMap, TerminalExpression.RegularAt, literalMap_eval, ih]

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

theorem branch_continuous (E : OrdinaryChartExpressions p a) : Continuous E.branch :=
  E.branch_analytic.continuous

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

/-- Branch coordinates together with the output coordinate. -/
def ordinarySnocBranch {p a : ℕ} (E : OrdinaryChartExpressions p a) :
    Space (p + 4) → Space (a + 1) :=
  fun x => Fin.snoc (E.branch x) (E.output x)

theorem ordinarySnocBranch_analytic {p a : ℕ} (E : OrdinaryChartExpressions p a) :
    AnalyticOnNhd ℝ (ordinarySnocBranch E) univ := by
  rw [analyticOnNhd_pi_iff]
  intro k
  refine Fin.lastCases ?_ ?_ k
  · have hfun : (fun x => ordinarySnocBranch E x (Fin.last a)) = E.output := by
      funext x
      simp [ordinarySnocBranch, Fin.snoc_last]
    rw [hfun]
    exact E.output_analytic
  · intro j
    have hfun : (fun x => ordinarySnocBranch E x j.castSucc) = fun x => E.branch x j := by
      funext x
      simp [ordinarySnocBranch, Fin.snoc_castSucc]
    rw [hfun]
    exact (analyticOnNhd_pi_iff.mp E.branch_analytic) j

theorem ordinarySnocBranch_onBase {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) :
    AnalyticOnNhd ℝ (ordinarySnocBranch E) (ordinaryInnerBase E center ρ) :=
  (ordinarySnocBranch_analytic E).mono fun _ _ => mem_univ _

/-- The letter graph: the argument branch plus its output coordinate. -/
def ordinarySnocGraph {p a : ℕ} (E : OrdinaryChartExpressions p a) (center : Space a)
    (ρ : ℝ) : RegularGraph (p + 4) (a + 1) :=
  explicitArgumentGraph (ordinaryInnerBase E center ρ) (ordinaryInnerBase_open E center ρ)
    (ordinarySnocBranch E) (ordinarySnocBranch_onBase E center ρ)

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

def graphCoordExpr {p a : ℕ} (E : OrdinaryChartExpressions p a) :
    Fin (a + 1) → EmptyTerminalExpression (p + (4 + (a + 1))) :=
  Fin.snoc (fun j => literalMap chartSlot (E.branchExpr j)) (literalMap chartSlot E.outputExpr)

theorem graphCoordExpr_eval {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (z : Space (p + (4 + (a + 1)))) (k : Fin (a + 1)) :
    (graphCoordExpr E k).eval z = ordinarySnocBranch E (chartPoint z) k := by
  refine Fin.lastCases ?_ ?_ k
  · rw [graphCoordExpr, Fin.snoc_last, literalMap_eval, chartPoint_eq]
    simp [ordinarySnocBranch, Fin.snoc_last, OrdinaryChartExpressions.output]
  · intro j
    rw [graphCoordExpr, Fin.snoc_castSucc, literalMap_eval, chartPoint_eq]
    simp [ordinarySnocBranch, Fin.snoc_castSucc, OrdinaryChartExpressions.branch]

theorem graphCoordExpr_regular {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (z : Space (p + (4 + (a + 1)))) (k : Fin (a + 1)) :
    (graphCoordExpr E k).RegularAt z := by
  refine Fin.lastCases ?_ ?_ k
  · rw [graphCoordExpr, Fin.snoc_last]
    exact (literalMap_regular chartSlot E.outputExpr z).mpr (E.output_regular (chartPoint z))
  · intro j
    rw [graphCoordExpr, Fin.snoc_castSucc]
    exact (literalMap_regular chartSlot (E.branchExpr j) z).mpr
      (E.branch_regular (chartPoint z) j)

def ordinaryMismatchExpr {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) :
    EmptyTerminalExpression (p + (4 + (a + 1))) :=
  Literal.sub (.coordinate (extraSlot (Fin.last a)))
    (.analytic a (transferOperation K center ρ hρ hdom)
      fun j => .coordinate (extraSlot (Fin.castAdd 1 j)))

theorem ordinaryMismatchExpr_eval {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (parameter : Space p) (endpoint : Space 4)
    (extra : Space (a + 1)) :
    (ordinaryMismatchExpr K center ρ hρ hdom).eval
        (Fin.append parameter (Fin.append endpoint extra)) =
      extra (Fin.last a) - K.transfer (fun j => extra (Fin.castAdd 1 j)) := by
  simp [ordinaryMismatchExpr, Literal.sub, transferOperation, TerminalExpression.eval,
    append_extraSlot, sub_eq_add_neg]

theorem ordinaryMismatchExpr_regular {p a : ℕ} (K : ScalarKernel a) (center : Space a)
    (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ)
    (z : Space (p + (4 + (a + 1)))) (hz : slotMap z ∈ ball center (ρ / 2)) :
    (ordinaryMismatchExpr K center ρ hρ hdom).RegularAt z := by
  rw [ordinaryMismatchExpr, Literal.regular_sub]
  refine ⟨trivial, ?_⟩
  refine ⟨fun j => trivial, ?_⟩
  have hslot : slotMap z = fun j => z (extraSlot (Fin.castAdd 1 j)) := rfl
  rw [hslot] at hz
  simpa [transferOperation, TerminalExpression.eval] using hz

def ordinaryGraphEquationExpr {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (k : Fin (a + 1)) : EmptyTerminalExpression (p + (4 + (a + 1))) :=
  Literal.sub (.coordinate (extraSlot k)) (graphCoordExpr E k)

theorem ordinaryGraphEquationExpr_eval {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) (parameter : Space p) (endpoint : Space 4)
    (extra : Space (a + 1)) (k : Fin (a + 1)) :
    (ordinaryGraphEquationExpr E k).eval
        (Fin.append parameter (Fin.append endpoint extra)) =
      (ordinarySnocGraph E center ρ).equation
        (Fin.append (Fin.append parameter endpoint) extra) k := by
  have hx := chartPoint_nested_append parameter endpoint extra
  simp [ordinaryGraphEquationExpr, Literal.sub, TerminalExpression.eval, append_extraSlot,
    graphCoordExpr_eval, hx, ordinarySnocGraph, explicitArgumentGraph, explicitArgumentEquation,
    firstBlock_append, lastBlock_append, sub_eq_add_neg]

theorem ordinaryGraphEquationExpr_regular {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (z : Space (p + (4 + (a + 1)))) (k : Fin (a + 1)) :
    (ordinaryGraphEquationExpr E k).RegularAt z := by
  rw [ordinaryGraphEquationExpr, Literal.regular_sub]
  exact ⟨trivial, graphCoordExpr_regular E z k⟩

def ordinarySystemExpr {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (E : OrdinaryChartExpressions p a) :
    Fin (1 + (a + 1)) → EmptyTerminalExpression (p + (4 + (a + 1))) :=
  Fin.append (fun _ : Fin 1 => ordinaryMismatchExpr K center ρ hρ hdom)
    (ordinaryGraphEquationExpr E)

theorem ordinarySystemExpr_regular {p a : ℕ} (K : ScalarKernel a) (center : Space a)
    (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (E : OrdinaryChartExpressions p a)
    (z : Space (p + (4 + (a + 1))))
    (hz : chartPoint z ∈ ordinaryInnerBase E center ρ ∧ slotMap z ∈ ball center (ρ / 2))
    (j : Fin (1 + (a + 1))) : (ordinarySystemExpr K center ρ hρ hdom E j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro q
    fin_cases q
    simp only [ordinarySystemExpr, Fin.append_left]
    exact ordinaryMismatchExpr_regular K center ρ hρ hdom z hz.2
  · intro k
    simp only [ordinarySystemExpr, Fin.append_right]
    exact ordinaryGraphEquationExpr_regular E z k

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

def ordinaryBranchMarginExpr {p a : ℕ} (E : OrdinaryChartExpressions p a) (center : Space a)
    (ρ : ℝ) (j : Fin a) : EmptyTerminalExpression (p + (4 + (a + 1))) :=
  squareMarginExpr (literalMap chartSlot (E.branchExpr j)) (center j) (ρ / 2)

def ordinarySlotMarginExpr {p a : ℕ} (center : Space a) (ρ : ℝ) (j : Fin a) :
    EmptyTerminalExpression (p + (4 + (a + 1))) :=
  squareMarginExpr (.coordinate (extraSlot (Fin.castAdd 1 j))) (center j) (ρ / 2)

def ordinaryMarginExpr {p a : ℕ} (E : OrdinaryChartExpressions p a) (center : Space a)
    (ρ : ℝ) : Fin (a + a) → EmptyTerminalExpression (p + (4 + (a + 1))) :=
  Fin.append (ordinaryBranchMarginExpr E center ρ) (fun j => ordinarySlotMarginExpr center ρ j)

theorem ordinaryMarginExpr_regular {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) (z : Space (p + (4 + (a + 1)))) (j : Fin (a + a)) :
    (ordinaryMarginExpr E center ρ j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro q
    simp only [ordinaryMarginExpr, Fin.append_left, ordinaryBranchMarginExpr]
    exact squareMarginExpr_regular _ _ _ z
      ((literalMap_regular chartSlot (E.branchExpr q) z).mpr
        (E.branch_regular (chartPoint z) q))
  · intro q
    simp only [ordinaryMarginExpr, Fin.append_right, ordinarySlotMarginExpr]
    exact squareMarginExpr_regular _ _ _ z trivial

theorem ordinaryMarginExpr_continuous {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) (j : Fin (a + a)) :
    Continuous fun z : Space (p + (4 + (a + 1))) => (ordinaryMarginExpr E center ρ j).eval z :=
  (AnalyticOnNhd.continuous fun z _ =>
    TerminalExpression.analyticAt_eval _ (ordinaryMarginExpr_regular E center ρ z j))

/-- Points whose chart image lies on the half-radius base and whose extra
argument slots lie in that same ball. -/
def ordinaryLiteralDomain {p a : ℕ} (E : OrdinaryChartExpressions p a) (center : Space a)
    (ρ : ℝ) : Set (Space (p + (4 + (a + 1)))) :=
  {z | chartPoint z ∈ ordinaryInnerBase E center ρ ∧ slotMap z ∈ ball center (ρ / 2)}

theorem ordinaryLiteralDomain_open {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) : IsOpen (ordinaryLiteralDomain E center ρ) := by
  have hEq : ordinaryLiteralDomain E center ρ =
      (chartPoint ⁻¹' ordinaryInnerBase E center ρ) ∩ (slotMap ⁻¹' ball center (ρ / 2)) := by
    ext z
    simp [ordinaryLiteralDomain]
  rw [hEq]
  exact (ordinaryInnerBase_open E center ρ).preimage chartPoint_continuous |>.inter
    (isOpen_ball.preimage slotMap_continuous)

theorem mem_ordinaryLiteralDomain_iff {p a : ℕ} (E : OrdinaryChartExpressions p a)
    (center : Space a) (ρ : ℝ) (hρ : 0 < ρ) (z : Space (p + (4 + (a + 1)))) :
    z ∈ ordinaryLiteralDomain E center ρ ↔
      ∀ j : Fin (a + a), 0 < (ordinaryMarginExpr E center ρ j).eval z := by
  have hhalf : 0 < ρ / 2 := half_pos hρ
  constructor
  · intro hz j
    refine Fin.addCases ?_ ?_ j
    · intro q
      rw [ordinaryMarginExpr, Fin.append_left, ordinaryBranchMarginExpr, squareMarginExpr_eval,
        literalMap_eval, chartPoint_eq]
      have hball : E.branch (chartPoint z) ∈ ball center (ρ / 2) :=
        (mem_ordinaryInnerBase_iff E center ρ (chartPoint z)).mp hz.1
      simpa [OrdinaryChartExpressions.branch] using
        (mem_ball_iff_coordinate_square_margins _ _ _ hhalf).mp hball q
    · intro q
      rw [ordinaryMarginExpr, Fin.append_right, ordinarySlotMarginExpr, squareMarginExpr_eval]
      have hball := (mem_ball_iff_coordinate_square_margins _ _ _ hhalf).mp hz.2 q
      simpa [slotMap, TerminalExpression.eval] using hball
  · intro h
    constructor
    · rw [mem_ordinaryInnerBase_iff]
      apply (mem_ball_iff_coordinate_square_margins _ _ _ hhalf).mpr
      intro q
      have hq := h (Fin.castAdd a q)
      rw [ordinaryMarginExpr, Fin.append_left, ordinaryBranchMarginExpr, squareMarginExpr_eval,
        literalMap_eval, chartPoint_eq] at hq
      simpa [OrdinaryChartExpressions.branch] using hq
    · apply (mem_ball_iff_coordinate_square_margins _ _ _ hhalf).mpr
      intro q
      have hq := h (Fin.natAdd a q)
      rw [ordinaryMarginExpr, Fin.append_right, ordinarySlotMarginExpr, squareMarginExpr_eval] at hq
      simpa [slotMap, TerminalExpression.eval] using hq

def ordinaryLiteralOpenSystem {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (E : OrdinaryChartExpressions p a) :
    OpenSystem p (4 + (a + 1)) (1 + (a + 1)) where
  domain := ordinaryLiteralDomain E center ρ
  domain_open := ordinaryLiteralDomain_open E center ρ
  equation := fun z => fun j => (ordinarySystemExpr K center ρ hρ hdom E j).eval z
  equation_analytic := by
    intro z hz
    refine AnalyticAt.pi fun j => ?_
    exact TerminalExpression.analyticAt_eval _
      (ordinarySystemExpr_regular K center ρ hρ hdom E z hz j)
  marginCount := a + a
  margin := fun j z => (ordinaryMarginExpr E center ρ j).eval z
  margin_analytic := by
    intro j z hz
    exact TerminalExpression.analyticAt_eval _ (ordinaryMarginExpr_regular E center ρ z j)
  margin_positive := by
    intro z hz j
    exact (mem_ordinaryLiteralDomain_iff E center ρ hρ z).mp hz j
  positive_margin_complete := by
    intro seq b hseq hlim hmargin
    have hpos : ∀ j, 0 < (ordinaryMarginExpr E center ρ j).eval b := by
      intro j
      obtain ⟨c, hc, hbound⟩ := hmargin j
      have hconv :=
        ((ordinaryMarginExpr_continuous E center ρ j).continuousAt.tendsto).comp hlim
      exact hc.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hconv
        (Eventually.of_forall hbound))
    exact (mem_ordinaryLiteralDomain_iff E center ρ hρ b).mpr hpos

def ordinaryLiteralTerminal {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (E : OrdinaryChartExpressions p a) :
    TerminalSystem (ordinaryLiteralOpenSystem K center ρ hρ hdom E) where
  callCount := 0
  call := Fin.elim0
  equation := ordinarySystemExpr K center ρ hρ hdom E
  margin := ordinaryMarginExpr E center ρ
  equation_identity := by
    intro z hz
    rfl
  margin_identity := by
    intro z hz j
    rfl
  equation_regular := by
    intro z hz j
    exact ordinarySystemExpr_regular K center ρ hρ hdom E z hz j
  margin_regular := by
    intro z hz j
    exact ordinaryMarginExpr_regular E center ρ z j

/-- The finite expression system of one ordinary half-radius letter. -/
def ordinaryInnerLetterSystem {p a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) (E : OrdinaryChartExpressions p a) :
    TerminalLetterSystem (ordinaryInnerPresentation K center ρ hρ hdom E) where
  auxiliary := a + 1
  graph := ordinarySnocGraph E center ρ
  base := rfl
  argumentSlot := ordinaryArgumentSlot a
  outputSlot := ordinaryOutputSlot a
  argument_identity := by
    intro x hx
    funext j
    simp [ordinarySnocGraph, explicitArgumentGraph, ordinarySnocBranch,
      ordinaryInnerPresentation_branch, ordinaryArgumentSlot_apply, castAdd_one_castSucc,
      Fin.snoc_castSucc]
  output_identity := by
    intro x hx
    simp [ordinarySnocGraph, explicitArgumentGraph, ordinarySnocBranch, Fin.snoc_last,
      ordinaryInnerPresentation_output]
  system := ordinaryLiteralOpenSystem K center ρ hρ hdom E
  terminal := ordinaryLiteralTerminal K center ρ hρ hdom E
  domain_graph := by
    intro parameter endpoint extra hz
    change Hilbert16.Graphs.firstBlockCLM (p + 4) (a + 1)
        (Fin.append (Fin.append parameter endpoint) extra) ∈ ordinaryInnerBase E center ρ
    rw [firstBlock_append]
    have hchart := chartPoint_nested_append parameter endpoint extra
    rw [← hchart]
    exact hz.1
  kernel_admissible := by
    intro parameter endpoint extra hz
    rw [ordinaryInnerPresentation_kernel, hdom]
    have hle : ρ / 2 ≤ ρ := by linarith
    have hslot : (fun j => extra (ordinaryArgumentSlot a j)) =
        slotMap (Fin.append parameter (Fin.append endpoint extra)) := by
      funext j
      simp [ordinaryArgumentSlot_apply, slotMap_nested_append]
    rw [hslot]
    exact ball_subset_ball hle hz.2
  graph_points := by
    intro parameter endpoint hx
    let x : Space (p + 4) := Fin.append parameter endpoint
    let extra : Space (a + 1) := ordinarySnocBranch E x
    change chartPoint (Fin.append parameter (Fin.append endpoint extra)) ∈
        ordinaryInnerBase E center ρ ∧
      slotMap (Fin.append parameter (Fin.append endpoint extra)) ∈ ball center (ρ / 2)
    have hchart := chartPoint_nested_append parameter endpoint extra
    refine ⟨?_, ?_⟩
    · rw [hchart]
      exact hx
    · rw [slotMap_nested_append]
      have hmem : E.branch x ∈ ball center (ρ / 2) :=
        (mem_ordinaryInnerBase_iff E center ρ x).mp hx
      have hproj : (fun j => extra (Fin.castAdd 1 j)) = E.branch x := by
        funext j
        simp [extra, ordinarySnocBranch, castAdd_one_castSucc, Fin.snoc_castSucc]
      simpa [hproj] using hmem
  equations := by
    intro parameter endpoint extra hz
    funext t
    refine Fin.addCases ?_ ?_ t
    · intro q
      fin_cases q
      simp [ordinaryLiteralOpenSystem, ordinarySystemExpr, Fin.append_left,
        ordinaryMismatchExpr_eval, ordinaryOutputSlot_eq, ordinaryInnerPresentation_kernel]
    · intro k
      simp [ordinaryLiteralOpenSystem, ordinarySystemExpr, Fin.append_right]
      exact ordinaryGraphEquationExpr_eval E center ρ parameter endpoint extra k

#print axioms ordinaryInnerPresentation
#print axioms ordinaryInnerLetterSystem

end Hilbert16.BoxKernels
