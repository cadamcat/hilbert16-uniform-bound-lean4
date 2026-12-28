import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.ExpressionRegularity
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalRecords.RegimeStatements
/-!
# Finite kernel regimes of unbounded terminal records

A fixed finite terminal system on a generated total-zero sequence either
retains one common bounded old-jet corner or compiles to a divergent finite
regular graph with exact retained residual formulas. The proof routes
per-kernel boundary reductions through one common subsequence, applies the
bounded-or-divergent alternative to the combined enlarged tuple, and
assembles the two branches. Sources: `11-counting.tex:704-836`;
`10-terminal.tex:846-1134`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Partial derivatives of a bounded analytic operation remain analytic on
the same ball: the Fréchet derivative is analytic, and evaluation at a
fixed direction is a continuous linear postcomposition. -/
theorem boundedAnalyticPartial_analytic {a : ℕ}
    (op : BoundedAnalyticOperation a) (k : Fin a) :
    AnalyticOnNhd ℝ (fun y => fderiv ℝ op.value y (Pi.single k 1))
      (Metric.ball op.center (2 * op.radius)) := by
  have hderiv : AnalyticOnNhd ℝ (fderiv ℝ op.value)
      (Metric.ball op.center (2 * op.radius)) :=
    op.analytic.fderiv
  have happly : AnalyticOnNhd ℝ
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)) ∘ (fderiv ℝ op.value))
      (Metric.ball op.center (2 * op.radius)) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).comp_analyticOnNhd hderiv
  have heq : ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)) ∘
      (fderiv ℝ op.value))
      = (fun y => fderiv ℝ op.value y (Pi.single k 1)) := rfl
  rw [heq] at happly
  exact happly

/-- The partial-derivative operation in one slot. -/
def partialOp {a : ℕ} (op : BoundedAnalyticOperation a) (k : Fin a) :
    BoundedAnalyticOperation a where
  center := op.center
  radius := op.radius
  radius_positive := op.radius_positive
  value := fun y => fderiv ℝ op.value y (Pi.single k 1)
  analytic := boundedAnalyticPartial_analytic op k

/-- Finite coordinate-weighted sum of higher-jet leaves for one primitive
call, folding the slot list into nested additions. -/
def formalPrimitiveSum {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (j : Fin calls) (word : List (Fin (P j).argumentCount)) (i : Fin D) :
    List (Fin (P j).argumentCount) → TerminalExpression P
  | [] => .constant 0
  | k :: rest =>
      .add (.mul (.constant (if (P j).slot k = i then 1 else 0))
        (.primitive j (k :: word))) (formalPrimitiveSum j word i rest)

/-- Finite sum of analytic partials against differentiated arguments. -/
def formalAnalyticSum {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (a : ℕ) (op : BoundedAnalyticOperation a)
    (args : Fin a → TerminalExpression P) (args' : Fin a → TerminalExpression P) :
    List (Fin a) → TerminalExpression P
  | [] => .constant 0
  | k :: rest =>
      .add (.mul (.analytic a (partialOp op k) args) (args' k))
        (formalAnalyticSum a op args args' rest)

/-- Formal partial derivative of a finite terminal expression in one
coordinate: primitive leaves step to higher jet words, analytic leaves use
analytic partials, and the finite rules cover the remaining constructors. -/
def formalDerivative {D calls : ℕ} {P : Fin calls → PrimitiveCall D} :
    TerminalExpression P → Fin D → TerminalExpression P
  | .constant _, _ => .constant 0
  | .coordinate j, i => .constant (if i = j then 1 else 0)
  | .primitive j word, i =>
      formalPrimitiveSum j word i Finset.univ.toList
  | .affineExponential c a, i => .mul (.affineExponential c a) (.constant (a i))
  | .rationalPower j q, i =>
      if i = j then .mul (.constant (q : ℝ)) (.rationalPower j (q - 1))
      else .constant 0
  | .add f g, i => .add (formalDerivative f i) (formalDerivative g i)
  | .mul f g, i =>
      .add (.mul (formalDerivative f i) g) (.mul f (formalDerivative g i))
  | .inv f, i =>
      .mul (.mul (.constant (-1)) (formalDerivative f i))
        (.mul (.inv f) (.inv f))
  | .analytic a op args, i =>
      formalAnalyticSum a op args (fun k => formalDerivative (args k) i)
        Finset.univ.toList

/-- Iterated independent jets of an analytic function are analytic: the
Fréchet derivative is analytic and evaluation at a fixed direction is a
continuous linear postcomposition. -/
theorem analytic_independentJet_analyticAt {n : ℕ}
    (word : List (Fin n)) (f : Space n → ℝ) (s : Set (Space n))
    (hf : AnalyticOnNhd ℝ f s) (x : Space n) (hx : x ∈ s) :
    AnalyticAt ℝ (independentJet word f) x := by
  revert x hx
  induction word with
  | nil =>
      intro y hy
      exact hf y hy
  | cons j rest ih =>
      intro y hy
      have hjet : AnalyticOnNhd ℝ (independentJet rest f) s :=
        fun z hz => ih z hz
      have hderiv : AnalyticOnNhd ℝ (fderiv ℝ (independentJet rest f)) s :=
        hjet.fderiv
      have hpartial : AnalyticOnNhd ℝ
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
            (fderiv ℝ (independentJet rest f))) s :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp_analyticOnNhd
          hderiv
      have heq : ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘
          (fderiv ℝ (independentJet rest f)))
          = (fun z => fderiv ℝ (independentJet rest f) z (Pi.single j 1)) :=
        rfl
      rw [heq] at hpartial
      exact hpartial y hy

/-- Primitive-call argument projections are differentiable, as finite
tuples of coordinate evaluations. -/
theorem primitiveCallArguments_differentiableAt {D : ℕ}
    (P : PrimitiveCall D) (x : Space D) :
    DifferentiableAt ℝ P.arguments x := by
  refine differentiableAt_pi.mpr fun k => ?_
  exact ((ContinuousLinearMap.proj (P.slot k) : Space D →L[ℝ] ℝ)).differentiableAt

/-- The Fréchet derivative of a primitive-call argument projection is the
projection itself applied to the direction. -/
theorem primitiveCallArguments_fderiv {D : ℕ} (P : PrimitiveCall D)
    (x v : Space D) (k : Fin P.argumentCount) :
    fderiv ℝ P.arguments x v k = v (P.slot k) := by
  have hPi : P.arguments =
      ⇑(ContinuousLinearMap.pi
        (fun k => (ContinuousLinearMap.proj (P.slot k) : Space D →L[ℝ] ℝ))) := by
    funext y l
    rfl
  have h : fderiv ℝ P.arguments x =
      ContinuousLinearMap.pi
        (fun k => (ContinuousLinearMap.proj (P.slot k) : Space D →L[ℝ] ℝ)) := by
    rw [hPi]
    exact ContinuousLinearMap.fderiv _
  rw [h]
  rfl

/-- Every regular terminal expression is differentiable at regular points,
once all used kernel transfers are analytic on their domains. -/
theorem formalDerivative_differentiable {D calls : ℕ}
    {P : Fin calls → PrimitiveCall D} (e : TerminalExpression P)
    (x : Space D) :
    (∀ j ∈ e.usedCalls,
      AnalyticOnNhd ℝ (P j).primitive.kernel.transfer
        (P j).primitive.kernel.domain) →
    e.RegularAt x → DifferentiableAt ℝ e.eval x := by
  intro hsmooth hreg
  induction e with
  | constant c => exact differentiableAt_const c
  | coordinate j =>
      exact ((ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ)).differentiableAt
  | primitive j word =>
      have hmem : (P j).arguments x ∈ (P j).primitive.kernel.domain := hreg
      have houter : DifferentiableAt ℝ
          (independentJet word (P j).primitive.kernel.transfer)
          ((P j).arguments x) :=
        (analytic_independentJet_analyticAt word _ _
          (hsmooth j (Finset.mem_singleton_self j)) _ hmem).differentiableAt
      have hinner : DifferentiableAt ℝ (P j).arguments x :=
        primitiveCallArguments_differentiableAt (P j) x
      exact houter.fun_comp' x hinner
  | affineExponential c a =>
      have hsum : DifferentiableAt ℝ (fun x : Space D => ∑ j, a j * x j) x := by
        have heq : (fun x : Space D => ∑ j, a j * x j)
            = (∑ j, fun x : Space D => a j * x j) := by
          funext y
          simp [Finset.sum_apply]
        rw [heq]
        refine DifferentiableAt.sum (fun j _ => ?_)
        exact ((ContinuousLinearMap.proj j :
          Space D →L[ℝ] ℝ).differentiableAt).const_mul (a j)
      have hinner : DifferentiableAt ℝ (fun x : Space D => c + ∑ j, a j * x j) x :=
        (differentiableAt_const c).add hsum
      exact (Real.differentiableAt_exp).fun_comp' x hinner
  | rationalPower j q =>
      have hpos : 0 < x j := hreg
      have hinner : DifferentiableAt ℝ (fun x : Space D => x j) x :=
        (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ).differentiableAt
      have houter : DifferentiableAt ℝ (fun y : ℝ => y ^ (q : ℝ)) (x j) :=
        Real.differentiableAt_rpow_const_of_ne _ hpos.ne'
      show DifferentiableAt ℝ (fun w : Space D => (w j : ℝ) ^ (q : ℝ)) x
      exact houter.fun_comp' x hinner
  | add f g ihf ihg =>
      exact (ihf (fun j hj => hsmooth j (Finset.mem_union_left _ hj)) hreg.1).add
        (ihg (fun j hj => hsmooth j (Finset.mem_union_right _ hj)) hreg.2)
  | mul f g ihf ihg =>
      exact (ihf (fun j hj => hsmooth j (Finset.mem_union_left _ hj)) hreg.1).mul
        (ihg (fun j hj => hsmooth j (Finset.mem_union_right _ hj)) hreg.2)
  | inv f ih =>
      exact (ih hsmooth hreg.1).inv hreg.2
  | analytic a op args ih =>
      have hball : (fun k => (args k).eval x) ∈ Metric.ball op.center op.radius :=
        hreg.2
      have hbig : (fun k => (args k).eval x) ∈
          Metric.ball op.center (2 * op.radius) := by
        apply Metric.ball_subset_ball _ hball
        have := op.radius_positive
        linarith
      have houter : DifferentiableAt ℝ op.value
          (fun k => (args k).eval x) :=
        (op.analytic _ hbig).differentiableAt
      have hinner : DifferentiableAt ℝ (fun x k => (args k).eval x) x := by
        refine differentiableAt_pi.mpr fun k => ?_
        exact ih k
          (fun j hj => hsmooth j (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hj⟩))
          (hreg.1 k)
      show DifferentiableAt ℝ
        (fun x : Space D => op.value (fun k => (args k).eval x)) x
      exact houter.fun_comp' x hinner

/-- Direction expansion in the coordinate basis: the Fréchet derivative at
a direction is the weighted sum of coordinate partials. -/
theorem fderiv_expand_single {n : ℕ} (F : Space n → ℝ) (y w : Space n) :
    fderiv ℝ F y w = ∑ k, w k • fderiv ℝ F y (Pi.single k 1) := by
  have hexpand : w = ∑ k, w k • Pi.single k (1 : ℝ) := by
    funext k'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k']
    · simp
    · intro b _ hb
      have h0 : (Pi.single (M := fun _ : Fin n => ℝ) b (1 : ℝ)) k' = 0 := by
        simp [Ne.symm hb]
      simp [h0]
    · simp
  conv_lhs => rw [hexpand]
  simp only [map_sum, map_smul]

/-- Evaluation of the primitive formal sum is the matching weighted jet sum. -/
theorem formalPrimitiveSum_eval {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (j : Fin calls) (word : List (Fin (P j).argumentCount)) (i : Fin D)
    (l : List (Fin (P j).argumentCount)) (x : Space D) :
    (formalPrimitiveSum j word i l).eval x
      = (l.map fun k => (if (P j).slot k = i then (1 : ℝ) else 0) *
        independentJet (k :: word) (P j).primitive.kernel.transfer
          ((P j).arguments x)).sum := by
  induction l with
  | nil => rfl
  | cons k rest ih =>
      simp only [formalPrimitiveSum, TerminalExpression.eval, List.map_cons,
        List.sum_cons, ih]

/-- Evaluation of the analytic formal sum is the matching partial sum. -/
theorem formalAnalyticSum_eval {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (a : ℕ) (op : BoundedAnalyticOperation a)
    (args : Fin a → TerminalExpression P)
    (args' : Fin a → TerminalExpression P)
    (l : List (Fin a)) (x : Space D) :
    (formalAnalyticSum a op args args' l).eval x
      = (l.map fun k => (partialOp op k).value (fun k => (args k).eval x) *
        (args' k).eval x).sum := by
  induction l with
  | nil => rfl
  | cons k rest ih =>
      simp only [formalAnalyticSum, TerminalExpression.eval, List.map_cons,
        List.sum_cons, ih]

/-- Formal derivatives evaluate correctly: the Fréchet derivative of every
regular terminal expression in a coordinate direction equals the evaluation
of its formal derivative, once all used kernel transfers are analytic. -/
theorem formalDerivative_eval {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) (i : Fin D) (x : Space D) :
    (∀ j ∈ e.usedCalls, AnalyticOnNhd ℝ (P j).primitive.kernel.transfer
      (P j).primitive.kernel.domain) →
    e.RegularAt x →
    fderiv ℝ e.eval x (Pi.single i 1) = (formalDerivative e i).eval x := by
  induction e with
  | constant c =>
      intro hsmooth hreg
      show fderiv ℝ (fun _ : Space D => c) x (Pi.single i 1) = 0
      rw [fderiv_const_apply, ContinuousLinearMap.zero_apply]
  | coordinate j =>
      intro hsmooth hreg
      have hPi : (fun x : Space D => x j)
          = ⇑(ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) := by
        funext y
        rfl
      have h : fderiv ℝ (fun x : Space D => x j) x
          = (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) := by
        rw [hPi]
        exact ContinuousLinearMap.fderiv _
      show fderiv ℝ (fun x : Space D => x j) x (Pi.single i 1)
        = (if i = j then (1 : ℝ) else 0)
      rw [h]
      show ((ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ)) (Pi.single i 1)
        = (if i = j then (1 : ℝ) else 0)
      show (Pi.single (M := fun _ : Fin D => ℝ) i (1 : ℝ)) j
        = (if i = j then (1 : ℝ) else 0)
      by_cases h : i = j <;> simp [h]
  | primitive j word =>
      intro hsmooth hreg
      have hmem : (P j).arguments x ∈ (P j).primitive.kernel.domain := hreg
      have hjet : AnalyticOnNhd ℝ
          (independentJet word (P j).primitive.kernel.transfer)
          ((P j).primitive.kernel.domain) := fun y hy =>
        analytic_independentJet_analyticAt word _ _
          (hsmooth j (Finset.mem_singleton_self j)) y hy
      have houter : DifferentiableAt ℝ
          (independentJet word (P j).primitive.kernel.transfer)
          ((P j).arguments x) := (hjet _ hmem).differentiableAt
      have hinner : DifferentiableAt ℝ (P j).arguments x :=
        primitiveCallArguments_differentiableAt (P j) x
      have hcomp : fderiv ℝ (independentJet word
          (P j).primitive.kernel.transfer ∘ (P j).arguments) x
          = (fderiv ℝ (independentJet word
            (P j).primitive.kernel.transfer) ((P j).arguments x)).comp
            (fderiv ℝ (P j).arguments x) :=
        fderiv_comp x houter hinner
      have hdir : ∀ k, fderiv ℝ (P j).arguments x (Pi.single i 1) k
          = (Pi.single (M := fun _ : Fin D => ℝ) i (1 : ℝ)) ((P j).slot k) :=
        fun k => by
          rw [primitiveCallArguments_fderiv]
      show fderiv ℝ (independentJet word (P j).primitive.kernel.transfer ∘
          (P j).arguments) x (Pi.single i 1)
        = (formalPrimitiveSum j word i Finset.univ.toList).eval x
      rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_expand_single,
        formalPrimitiveSum_eval, Finset.sum_map_toList]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hdir, independentJet, Pi.single_apply, smul_eq_mul]
  | add f g ihf ihg =>
      intro hsmooth hreg
      have hdf : DifferentiableAt ℝ f.eval x :=
        formalDerivative_differentiable f x
          (fun j hj => hsmooth j (Finset.mem_union_left _ hj)) hreg.1
      have hdg : DifferentiableAt ℝ g.eval x :=
        formalDerivative_differentiable g x
          (fun j hj => hsmooth j (Finset.mem_union_right _ hj)) hreg.2
      have ihf' := ihf (fun j hj => hsmooth j (Finset.mem_union_left _ hj)) hreg.1
      have ihg' := ihg (fun j hj => hsmooth j (Finset.mem_union_right _ hj)) hreg.2
      show fderiv ℝ (f.eval + g.eval) x (Pi.single i 1)
        = (formalDerivative f i).eval x + (formalDerivative g i).eval x
      rw [fderiv_add hdf hdg, ContinuousLinearMap.add_apply, ihf', ihg']
  | mul f g ihf ihg =>
      intro hsmooth hreg
      have hdf : DifferentiableAt ℝ f.eval x :=
        formalDerivative_differentiable f x
          (fun j hj => hsmooth j (Finset.mem_union_left _ hj)) hreg.1
      have hdg : DifferentiableAt ℝ g.eval x :=
        formalDerivative_differentiable g x
          (fun j hj => hsmooth j (Finset.mem_union_right _ hj)) hreg.2
      have ihf' := ihf (fun j hj => hsmooth j (Finset.mem_union_left _ hj)) hreg.1
      have ihg' := ihg (fun j hj => hsmooth j (Finset.mem_union_right _ hj)) hreg.2
      show fderiv ℝ (f.eval * g.eval) x (Pi.single i 1)
        = (formalDerivative f i).eval x * g.eval x
          + f.eval x * (formalDerivative g i).eval x
      rw [fderiv_mul hdf hdg]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      rw [ihf', ihg']
      ring
  | inv f ih =>
      intro hsmooth hreg
      have hdf : DifferentiableAt ℝ f.eval x :=
        formalDerivative_differentiable f x hsmooth hreg.1
      have hne : f.eval x ≠ 0 := hreg.2
      have ih' := ih hsmooth hreg.1
      have hout : DifferentiableAt ℝ Inv.inv (f.eval x) :=
        (hasFDerivAt_inv hne).differentiableAt
      have hcomp : fderiv ℝ (Inv.inv ∘ f.eval) x
          = (fderiv ℝ Inv.inv (f.eval x)).comp (fderiv ℝ f.eval x) :=
        fderiv_comp x hout hdf
      have hinv : fderiv ℝ Inv.inv (f.eval x)
          = -ContinuousLinearMap.mulLeftRight ℝ ℝ (f.eval x)⁻¹ (f.eval x)⁻¹ :=
        fderiv_inv' hne
      show fderiv ℝ (Inv.inv ∘ f.eval) x (Pi.single i 1)
        = -1 * (formalDerivative f i).eval x
          * (((f.eval x)⁻¹) * ((f.eval x)⁻¹))
      rw [hcomp, ContinuousLinearMap.comp_apply, ih', hinv]
      simp only [ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.mulLeftRight_apply]
      ring
  | affineExponential c a =>
      intro hsmooth hreg
      have hsumdiff : ∀ j, DifferentiableAt ℝ (fun x : Space D => a j * x j) x :=
        fun j => ((ContinuousLinearMap.proj j :
          Space D →L[ℝ] ℝ).differentiableAt).const_mul (a j)
      have hsumdiff' : DifferentiableAt ℝ (fun x : Space D => ∑ j, a j * x j) x := by
        have heq : (fun x : Space D => ∑ j, a j * x j)
            = ∑ j, (fun x : Space D => a j * x j) := by
          funext y
          simp [Finset.sum_apply]
        rw [heq]
        exact DifferentiableAt.sum (fun j _ => hsumdiff j)
      have hcdiff : DifferentiableAt ℝ
          (fun x : Space D => c + ∑ j, a j * x j) x :=
        (differentiableAt_const c).add hsumdiff'
      have hexp : fderiv ℝ (fun x : Space D => Real.exp (c + ∑ j, a j * x j)) x
          = Real.exp (c + ∑ j, a j * x j) • fderiv ℝ
            (fun x : Space D => c + ∑ j, a j * x j) x :=
        fderiv_exp hcdiff
      have hinner : ∀ v, fderiv ℝ (fun x : Space D => c + ∑ j, a j * x j) x v
          = ∑ j, a j * v j := by
        intro v
        have e1 : (fun x : Space D => c + ∑ j, a j * x j)
            = (fun _ => c) + (∑ j, (fun x : Space D => a j * x j)) := by
          funext y
          simp [Finset.sum_apply, Pi.add_apply]
        rw [e1, fderiv_add (differentiableAt_const c)
          (DifferentiableAt.sum (fun j _ => hsumdiff j)),
          fderiv_sum (fun j _ => hsumdiff j)]
        simp only [add_apply, fderiv_const_apply, zero_apply, zero_add,
          FunLike.coe_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        have hcj : fderiv ℝ (fun x : Space D => x j) x
            = (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) := by
          have hPij : (fun x : Space D => x j)
              = ⇑(ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) := by
            funext y
            rfl
          rw [hPij]
          exact ContinuousLinearMap.fderiv _
        have e2 : fderiv ℝ (fun x : Space D => a j * x j) x
            = a j • (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) := by
          show fderiv ℝ (fun y => a j *
              (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) y) x
            = a j • (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ)
          rw [fderiv_const_mul
            ((ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ).differentiableAt)
            (a j)]
          have hcj' : fderiv ℝ ⇑(ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) x
              = (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) :=
            ContinuousLinearMap.fderiv _
          rw [hcj']
        rw [e2]
        simp [smul_eq_mul]
      show fderiv ℝ (fun x : Space D => Real.exp (c + ∑ j, a j * x j)) x
          (Pi.single i 1)
        = Real.exp (c + ∑ j, a j * x j) * (a i)
      rw [hexp]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hinner]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb, Ne.symm hb]
      · simp
  | rationalPower j q =>
      intro hsmooth hreg
      have hpos : 0 < x j := hreg
      have hinnerHf : HasFDerivAt (fun x : Space D => x j)
          (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ) x :=
        (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ).hasFDerivAt
      have houter1 : HasDerivAt (fun y : ℝ => y ^ (q : ℝ))
          (1 * (q : ℝ) * (x j) ^ ((q : ℝ) - 1)) (x j) := by
        simpa using
          HasDerivAt.rpow_const (p := (q : ℝ)) (hasDerivAt_id _) (Or.inl hpos.ne')
      have hcomp : HasFDerivAt (fun x : Space D => (x j : ℝ) ^ (q : ℝ))
          ((1 * (q : ℝ) * (x j) ^ ((q : ℝ) - 1)) •
            (ContinuousLinearMap.proj j : Space D →L[ℝ] ℝ)) x :=
        HasDerivAt.comp_hasFDerivAt (f := fun x : Space D => x j) x houter1
          hinnerHf
      simp only [TerminalExpression.eval, Real.rpow_eq_pow]
      conv_rhs => unfold formalDerivative
      by_cases h : i = j
      · rw [h, if_pos rfl]
        simp only [TerminalExpression.eval, Real.rpow_eq_pow, Rat.cast_sub]
        rw [hcomp.fderiv]
        simp only [smul_apply, smul_eq_mul]
        simp
      · rw [if_neg h]
        simp only [TerminalExpression.eval]
        rw [hcomp.fderiv]
        simp only [smul_apply, smul_eq_mul]
        simp [h]
  | analytic a op args ih =>
      intro hsmooth hreg
      have hdiff : ∀ k, DifferentiableAt ℝ (args k).eval x := fun k =>
        formalDerivative_differentiable (args k) x
          (fun j hj => hsmooth j (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hj⟩))
          (hreg.1 k)
      have hval : ∀ k, fderiv ℝ (args k).eval x (Pi.single i 1)
          = (formalDerivative (args k) i).eval x := fun k =>
        ih k (fun j hj => hsmooth j (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ k, hj⟩)) (hreg.1 k)
      have hball : (fun k => (args k).eval x) ∈ Metric.ball op.center op.radius :=
        hreg.2
      have hbig : (fun k => (args k).eval x) ∈
          Metric.ball op.center (2 * op.radius) := by
        apply Metric.ball_subset_ball _ hball
        have := op.radius_positive
        linarith
      have houter : DifferentiableAt ℝ op.value (fun k => (args k).eval x) :=
        (op.analytic _ hbig).differentiableAt
      have hinner : DifferentiableAt ℝ (fun x k => (args k).eval x) x :=
        differentiableAt_pi.mpr (fun k => hdiff k)
      have hcomp : fderiv ℝ (op.value ∘ (fun x k => (args k).eval x)) x
          = (fderiv ℝ op.value (fun k => (args k).eval x)).comp
            (fderiv ℝ (fun x k => (args k).eval x) x) :=
        fderiv_comp x houter hinner
      have hkk : ∀ k, (fderiv ℝ (fun x k => (args k).eval x) x (Pi.single i 1)) k
          = fderiv ℝ (args k).eval x (Pi.single i 1) := by
        intro k
        have hpk : DifferentiableAt ℝ
            ⇑(ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ)
            ((fun x k => (args k).eval x) x) :=
          (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).differentiableAt
        have hc : fderiv ℝ (⇑(ContinuousLinearMap.proj k :
            (Fin a → ℝ) →L[ℝ] ℝ) ∘ (fun x k => (args k).eval x)) x
            = (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
              (fderiv ℝ (fun x k => (args k).eval x) x) := by
          rw [fderiv_comp x hpk hinner]
          congr 1
          exact ContinuousLinearMap.fderiv _
        have hc2 : fderiv ℝ (⇑(ContinuousLinearMap.proj k :
            (Fin a → ℝ) →L[ℝ] ℝ) ∘ (fun x k => (args k).eval x)) x
              (Pi.single i 1)
            = ((ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
              (fderiv ℝ (fun x k => (args k).eval x) x)) (Pi.single i 1) :=
          DFunLike.congr_fun hc (Pi.single i 1)
        have hcc : fderiv ℝ (⇑(ContinuousLinearMap.proj k :
            (Fin a → ℝ) →L[ℝ] ℝ) ∘ (fun x k => (args k).eval x)) x
              (Pi.single i 1)
            = fderiv ℝ (args k).eval x (Pi.single i 1) := rfl
        rw [hcc] at hc2
        have hproj : ((ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
              (fderiv ℝ (fun x k => (args k).eval x) x)) (Pi.single i 1)
            = ((fderiv ℝ (fun x k => (args k).eval x) x) (Pi.single i 1)) k :=
          rfl
        rw [hproj] at hc2
        exact hc2.symm
      show fderiv ℝ (op.value ∘ (fun x k => (args k).eval x)) x (Pi.single i 1)
        = (formalAnalyticSum a op args (fun k => formalDerivative (args k) i)
          Finset.univ.toList).eval x
      rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_expand_single,
        formalAnalyticSum_eval, Finset.sum_map_toList]
      apply Finset.sum_congr rfl
      intro k _
      rw [hkk k, hval k, smul_eq_mul]
      exact mul_comm _ _

/-- Regularity propagates through primitive formal sums: every leaf needs
the same kernel-domain membership. -/
theorem formalPrimitiveSum_regular {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (j : Fin calls) (word : List (Fin (P j).argumentCount)) (i : Fin D)
    (l : List (Fin (P j).argumentCount)) (x : Space D)
    (hmem : ∀ k ∈ l, (P j).arguments x ∈ (P j).primitive.kernel.domain) :
    (formalPrimitiveSum j word i l).RegularAt x := by
  induction l with
  | nil =>
      trivial
  | cons k rest ih =>
      refine ⟨⟨trivial, hmem k List.mem_cons_self⟩,
        ih (fun k' hk' => hmem k' (List.mem_cons_of_mem k hk'))⟩

/-- Regularity propagates through analytic formal sums: partial-operation
nodes reuse the same ball with the original arguments, differentiated
arguments use their own regularity. -/
theorem formalAnalyticSum_regular {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (a : ℕ) (op : BoundedAnalyticOperation a)
    (args : Fin a → TerminalExpression P)
    (args' : Fin a → TerminalExpression P)
    (l : List (Fin a)) (x : Space D)
    (hargs : ∀ k ∈ l, (args' k).RegularAt x)
    (hargs0 : ∀ k, (args k).RegularAt x)
    (hball : (fun k => (args k).eval x) ∈ Metric.ball op.center op.radius) :
    (formalAnalyticSum a op args args' l).RegularAt x := by
  induction l with
  | nil =>
      trivial
  | cons k rest ih =>
      refine ⟨⟨⟨hargs0, hball⟩, hargs k List.mem_cons_self⟩,
        ih (fun k' hk' => hargs k' (List.mem_cons_of_mem k hk'))⟩

/-- Regularity propagates through formal derivatives: the formal derivative
is regular wherever the original expression is. -/
theorem formalDerivative_regular {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) (i : Fin D) (x : Space D) :
    e.RegularAt x → (formalDerivative e i).RegularAt x := by
  induction e with
  | constant c =>
      intro hreg
      trivial
  | coordinate j =>
      intro hreg
      trivial
  | primitive j word =>
      intro hreg
      exact formalPrimitiveSum_regular j word i _ x (fun k _ => hreg)
  | affineExponential c a =>
      intro hreg
      exact ⟨hreg, trivial⟩
  | rationalPower j q =>
      intro hreg
      unfold formalDerivative
      split_ifs with h
      · exact ⟨trivial, hreg⟩
      · trivial
  | add f g ihf ihg =>
      intro hreg
      exact ⟨ihf hreg.1, ihg hreg.2⟩
  | mul f g ihf ihg =>
      intro hreg
      exact ⟨⟨ihf hreg.1, hreg.2⟩, ⟨hreg.1, ihg hreg.2⟩⟩
  | inv f ih =>
      intro hreg
      exact ⟨⟨trivial, ih hreg.1⟩, hreg, hreg⟩
  | analytic a op args ih =>
      intro hreg
      exact formalAnalyticSum_regular a op args _ _ x
        (fun k _ => ih k (hreg.1 k)) hreg.1 hreg.2

/-- The formal derivative compiler: value identity plus regularity
propagation, from analytic kernel transfers. -/
theorem formalDerivative_proof :
    Hilbert16.TerminalRecords.TerminalExpressionFormalDerivativeStatement := by
  intro D calls P e i hsmooth
  exact ⟨formalDerivative e i,
    fun x hreg => formalDerivative_eval e i x hsmooth hreg,
    fun x hreg => formalDerivative_regular e i x hreg⟩

#print axioms formalDerivative_proof

/-- Renaming one primitive call along a coordinate embedding: slots compose,
the kernel model is unchanged. -/
def renameCall {D D' : ℕ} (P : PrimitiveCall D) (embed : Fin D ↪ Fin D') :
    PrimitiveCall D' where
  argumentCount := P.argumentCount
  primitive := P.primitive
  slot := P.slot.trans embed

/-- Extended affine coefficients along an embedding: supported on the image,
zero elsewhere, by a finite sum (no choice needed). -/
def extendCoeff {D D' : ℕ} (embed : Fin D ↪ Fin D') (a : Space D) : Space D' :=
  fun k => ∑ j, if embed j = k then a j else 0

/-- Extended coefficients evaluate through precomposition. -/
theorem extendCoeff_identity {D D' : ℕ} (embed : Fin D ↪ Fin D')
    (a : Space D) (x' : Space D') (c : ℝ) :
    (c + ∑ k, extendCoeff embed a k * x' k)
      = (c + ∑ j, a j * x' (embed j)) := by
  congr 1
  unfold extendCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq']
  simp

/-- Renaming a finite terminal expression along a coordinate embedding into
one uniform call family. -/
def renameExpression {D D' calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (embed : Fin D ↪ Fin D') : TerminalExpression P →
      TerminalExpression (fun j => renameCall (P j) embed)
  | .constant c => .constant c
  | .coordinate j => .coordinate (embed j)
  | .primitive j word => .primitive j word
  | .affineExponential c a => .affineExponential c (extendCoeff embed a)
  | .rationalPower j q => .rationalPower (embed j) q
  | .add f g => .add (renameExpression embed f) (renameExpression embed g)
  | .mul f g => .mul (renameExpression embed f) (renameExpression embed g)
  | .inv f => .inv (renameExpression embed f)
  | .analytic a op args => .analytic a op (fun k => renameExpression embed (args k))

/-- Renamed call arguments are original arguments through precomposition. -/
theorem renameCall_arguments {D D' calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (embed : Fin D ↪ Fin D') (j : Fin calls) (x' : Space D') :
    (renameCall (P j) embed).arguments x'
      = (P j).arguments (fun j => x' (embed j)) := by
  funext k
  rfl

/-- Renamed expressions evaluate through precomposition. -/
theorem renameExpression_eval {D D' calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (embed : Fin D ↪ Fin D') (e : TerminalExpression P) (x' : Space D') :
    (renameExpression embed e).eval x'
      = e.eval (fun j => x' (embed j)) := by
  induction e with
  | constant c => rfl
  | coordinate j => rfl
  | primitive j word =>
      show independentJet word (P j).primitive.kernel.transfer
          ((renameCall (P j) embed).arguments x')
        = independentJet word (P j).primitive.kernel.transfer
          ((P j).arguments (fun j => x' (embed j)))
      rw [renameCall_arguments]
  | affineExponential c a =>
      show Real.exp (c + ∑ k, extendCoeff embed a k * x' k)
        = Real.exp (c + ∑ j, a j * (fun j => x' (embed j)) j)
      rw [extendCoeff_identity]
  | rationalPower j q => rfl
  | add f g ihf ihg =>
      show (renameExpression embed f).eval x' + (renameExpression embed g).eval x'
        = f.eval _ + g.eval _
      rw [ihf, ihg]
  | mul f g ihf ihg =>
      show (renameExpression embed f).eval x' * (renameExpression embed g).eval x'
        = f.eval _ * g.eval _
      rw [ihf, ihg]
  | inv f ih =>
      show ((renameExpression embed f).eval x')⁻¹ = (f.eval _)⁻¹
      rw [ih]
  | analytic a op args ih =>
      show op.value (fun k => (renameExpression embed (args k)).eval x')
        = op.value (fun k => (args k).eval (fun j => x' (embed j)))
      congr 1
      funext k
      exact ih k

/-- Renamed expressions are regular through precomposition. -/
theorem renameExpression_regular {D D' calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (embed : Fin D ↪ Fin D') (e : TerminalExpression P) (x' : Space D') :
    (renameExpression embed e).RegularAt x'
      ↔ e.RegularAt (fun j => x' (embed j)) := by
  induction e with
  | constant c => exact Iff.rfl
  | coordinate j => exact Iff.rfl
  | primitive j word =>
      change (renameCall (P j) embed).arguments x' ∈ (P j).primitive.kernel.domain
        ↔ (P j).arguments (fun j => x' (embed j)) ∈ (P j).primitive.kernel.domain
      rw [renameCall_arguments]
      exact Iff.rfl
  | affineExponential c a => exact Iff.rfl
  | rationalPower j q => exact Iff.rfl
  | add f g ihf ihg =>
      show _ ∧ _ ↔ _ ∧ _
      rw [ihf, ihg]
  | mul f g ihf ihg =>
      show _ ∧ _ ↔ _ ∧ _
      rw [ihf, ihg]
  | inv f ih =>
      show _ ∧ _ ≠ _ ↔ _ ∧ _ ≠ _
      rw [ih, renameExpression_eval]
  | analytic a op args ih =>
      show ((∀ k, (renameExpression embed (args k)).RegularAt x')
          ∧ ((fun k => (renameExpression embed (args k)).eval x')
            ∈ Metric.ball op.center op.radius))
        ↔ ((∀ k, (args k).RegularAt (fun j => x' (embed j)))
          ∧ ((fun k => (args k).eval (fun j => x' (embed j)))
            ∈ Metric.ball op.center op.radius))
      have heval : ∀ k, (renameExpression embed (args k)).eval x'
          = (args k).eval (fun j => x' (embed j)) :=
        fun k => renameExpression_eval embed (args k) x'
      simp only [heval]
      constructor
      · intro h
        exact ⟨fun k => (ih k).mp (h.1 k), h.2⟩
      · intro h
        exact ⟨fun k => (ih k).mpr (h.1 k), h.2⟩

/-- Components of a Fréchet derivative into a finite tuple are the
derivatives of the components. -/
theorem fderiv_pi_component {D a : ℕ} (F : Space D → Fin a → ℝ) (x v : Space D)
    (k : Fin a) (hF : ∀ k, DifferentiableAt ℝ (fun x => F x k) x) :
    (fderiv ℝ F x v) k = fderiv ℝ (fun x => F x k) x v := by
  have hpk : DifferentiableAt ℝ
      ⇑(ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ) (F x) :=
    (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).differentiableAt
  have hFdiff : DifferentiableAt ℝ F x :=
    differentiableAt_pi.mpr (fun k => hF k)
  have hc : fderiv ℝ (⇑(ContinuousLinearMap.proj k :
      (Fin a → ℝ) →L[ℝ] ℝ) ∘ F) x
      = (ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
        (fderiv ℝ F x) := by
    rw [fderiv_comp x hpk hFdiff]
    congr 1
    exact ContinuousLinearMap.fderiv _
  have hcc : fderiv ℝ (⇑(ContinuousLinearMap.proj k :
      (Fin a → ℝ) →L[ℝ] ℝ) ∘ F) x v
      = ((ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
        (fderiv ℝ F x)) v :=
    DFunLike.congr_fun hc v
  have hproj : ((ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ).comp
        (fderiv ℝ F x)) v = ((fderiv ℝ F x) v) k := rfl
  have hfun : (⇑(ContinuousLinearMap.proj k : (Fin a → ℝ) →L[ℝ] ℝ) ∘ F)
      = (fun x => F x k) := rfl
  rw [hfun] at hcc
  rw [hproj] at hcc
  exact hcc.symm

/-- Forgetting the empty block: combined points project to enlarged points. -/
def projCombined {N : ℕ} (z : Space (N + 0)) : Space N :=
  fun k => z (Fin.castAdd 0 k)

/-- The forgetful projection is continuous. -/
theorem projCombined_continuous {N : ℕ} : Continuous (projCombined (N := N)) :=
  continuous_pi fun k => continuous_apply _

/-- The trivial enlarged graph over the full base: no extra coordinates,
exact zero residuals live on the original tuple. -/
def trivialEnlargedGraph (N : ℕ) : RegularGraph N 0 where
  base := Set.univ
  base_open := isOpen_univ
  branch := fun _ => 0
  branch_analytic := analyticOnNhd_const
  equation := fun _ => 0
  ambient := Set.univ
  ambient_open := isOpen_univ
  equation_analytic := analyticOnNhd_const
  tied := fun x _ => ⟨trivial, Subsingleton.elim _ _⟩
  regular := by
    intro x _
    constructor
    · intro y z _
      exact Subsingleton.elim y z
    · intro y
      exact ⟨0, Subsingleton.elim _ _⟩
  unique := by
    intro x _ y _ _
    exact Subsingleton.elim _ _

/-- Appending the trivial branch and projecting back is the identity. -/
theorem appendProjCombined {N : ℕ} (z : Space (N + 0)) :
    Fin.append (projCombined z) 0 = z := by
  refine funext (Fin.addCases (fun k => ?_) (fun k => ?_))
  · exact Fin.append_left _ _ _
  · exact Fin.elim0 k

/-- Projecting an appended tuple recovers the original. -/
theorem projAppendCombined {N : ℕ} (x : Space N) :
    projCombined (Fin.append x 0) = x := by
  funext k
  show (Fin.append x 0) (Fin.castAdd 0 k) = x k
  exact Fin.append_left _ _ _

/-- The forgetful projection sends basis directions to basis directions. -/
theorem projCombined_fderiv_dir {N : ℕ} (j : Fin N) (z : Space (N + 0)) :
    fderiv ℝ (fun (z : Space (N + 0)) (k : Fin N) => z (Fin.castAdd 0 k)) z
      (Pi.single (Fin.castAdd 0 j) 1) = Pi.single j 1 := by
  funext k
  have hcoord : fderiv ℝ (fun z : Space (N + 0) => z (Fin.castAdd 0 k)) z
      = (ContinuousLinearMap.proj (Fin.castAdd 0 k) : Space (N + 0) →L[ℝ] ℝ) := by
    have hPi : (fun z : Space (N + 0) => z (Fin.castAdd 0 k))
        = ⇑(ContinuousLinearMap.proj (Fin.castAdd 0 k) : Space (N + 0) →L[ℝ] ℝ) := by
      funext y
      rfl
    rw [hPi]
    exact ContinuousLinearMap.fderiv _
  have hcompk : (fderiv ℝ (fun (z : Space (N + 0)) (k : Fin N) => z (Fin.castAdd 0 k)) z
      (Pi.single (Fin.castAdd 0 j) 1)) k
      = fderiv ℝ (fun z : Space (N + 0) => z (Fin.castAdd 0 k)) z
        (Pi.single (Fin.castAdd 0 j) 1) :=
    fderiv_pi_component _ _ _ k (fun k => ((ContinuousLinearMap.proj
      (Fin.castAdd 0 k) : Space (N + 0) →L[ℝ] ℝ)).differentiableAt)
  rw [hcompk, hcoord]
  show ((ContinuousLinearMap.proj (Fin.castAdd 0 k) : Space (N + 0) →L[ℝ] ℝ))
      (Pi.single (Fin.castAdd 0 j) 1) = Pi.single (M := fun _ : Fin N => ℝ) j 1 k
  have hsingle : ((ContinuousLinearMap.proj (Fin.castAdd 0 k) :
      Space (N + 0) →L[ℝ] ℝ)) (Pi.single (Fin.castAdd 0 j) 1)
      = Pi.single (M := fun _ : Fin (N + 0) => ℝ) (Fin.castAdd 0 j) 1
        (Fin.castAdd 0 k) :=
    ContinuousLinearMap.proj_apply _ _
  rw [hsingle]
  simp

/-- The original-coordinate embedding into the combined tuple. -/
def embedOriginal {a n : ℕ} (extra : ℕ) : Fin (a + n) ↪ Fin ((a + n + extra) + 0) :=
  (Fin.castAddEmb extra).trans (Fin.castAddEmb 0)

/-- Renamed terminal calls over the combined tuple. -/
def renamedCalls {a n m : ℕ} (extra : ℕ) {S : OpenSystem a n m}
    (E : TerminalSystem S) : Fin E.callCount → PrimitiveCall ((a + n + extra) + 0) :=
  fun j => renameCall (E.call j) (embedOriginal extra)

/-- Compiling generated expressions to terminal expressions over the renamed
calls: old equations and margins through the retained terminal system,
differentiation through formal derivatives. -/
def compileGenerated {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra) :
    OpenSystem.Expression S extra → TerminalExpression (renamedCalls extra E)
  | .constant c => .constant c
  | .coordinate j => .coordinate (Fin.castAdd 0 j)
  | .equation j => renameExpression (embedOriginal extra) (E.equation j)
  | .margin j => renameExpression (embedOriginal extra) (E.margin j)
  | .add f g => .add (compileGenerated E G f) (compileGenerated E G g)
  | .mul f g => .mul (compileGenerated E G f) (compileGenerated E G g)
  | .inv f => .inv (compileGenerated E G f)
  | .differentiate j f =>
      formalDerivative (compileGenerated E G f) (Fin.castAdd 0 j)

/-- Retained original coordinates through the combined embedding. -/
theorem embedOriginal_original {a n m extra : ℕ} {S : OpenSystem a n m}
    (z : Space ((a + n + extra) + 0)) :
    (fun k => z ((embedOriginal extra) k)) = S.original extra (projCombined z) := by
  funext k
  show z ((embedOriginal extra) k) = (projCombined z) (Fin.castAdd extra k)
  show z ((embedOriginal extra) k) = z (Fin.castAdd 0 (Fin.castAdd extra k))
  congr 1

/-- Forward compilation: at regular domain points, compiled residuals
evaluate to the original generated values and stay regular. -/
theorem compileGenerated_forward {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (e : OpenSystem.Expression S extra) (z : Space ((a + n + extra) + 0))
    (hz : projCombined z ∈ G.domain) (hreg : e.RegularAt (projCombined z)) :
    (compileGenerated E G e).eval z = e.eval (projCombined z) ∧
    (compileGenerated E G e).RegularAt z := by
  revert z hz hreg
  induction e with
  | constant c =>
      intro z hz hreg
      exact ⟨rfl, trivial⟩
  | coordinate j =>
      intro z hz hreg
      show z (Fin.castAdd 0 j) = (projCombined z) j ∧ _
      exact ⟨rfl, trivial⟩
  | equation j =>
      intro z hz hreg
      have hy : S.original extra (projCombined z) ∈ S.domain := hz.1
      have hemb : (fun k => z ((embedOriginal extra) k))
          = S.original extra (projCombined z) :=
        embedOriginal_original z
      have heval : (renameExpression (embedOriginal extra) (E.equation j)).eval z
          = S.equation (S.original extra (projCombined z)) j := by
        rw [renameExpression_eval, hemb]
        exact (congrFun (E.equation_identity _ hy) j).symm
      have hreg' : (renameExpression (embedOriginal extra) (E.equation j)).RegularAt z := by
        rw [renameExpression_regular, hemb]
        exact E.equation_regular _ hy j
      show (renameExpression (embedOriginal extra) (E.equation j)).eval z
          = S.equation (S.original extra (projCombined z)) j ∧ _
      exact ⟨heval, hreg'⟩
  | margin j =>
      intro z hz hreg
      have hy : S.original extra (projCombined z) ∈ S.domain := hz.1
      have hemb : (fun k => z ((embedOriginal extra) k))
          = S.original extra (projCombined z) :=
        embedOriginal_original z
      have heval : (renameExpression (embedOriginal extra) (E.margin j)).eval z
          = S.margin j (S.original extra (projCombined z)) := by
        rw [renameExpression_eval, hemb]
        exact (E.margin_identity _ hy j).symm
      have hreg' : (renameExpression (embedOriginal extra) (E.margin j)).RegularAt z := by
        rw [renameExpression_regular, hemb]
        exact E.margin_regular _ hy j
      show (renameExpression (embedOriginal extra) (E.margin j)).eval z
          = S.margin j (S.original extra (projCombined z)) ∧ _
      exact ⟨heval, hreg'⟩
  | add f g ihf ihg =>
      intro z hz hreg
      have hef := ihf z hz hreg.1
      have heg := ihg z hz hreg.2
      show (compileGenerated E G f).eval z + (compileGenerated E G g).eval z
        = f.eval (projCombined z) + g.eval (projCombined z) ∧ _
      exact ⟨by rw [hef.1, heg.1], ⟨(hef.2), (heg.2)⟩⟩
  | mul f g ihf ihg =>
      intro z hz hreg
      have hef := ihf z hz hreg.1
      have heg := ihg z hz hreg.2
      show (compileGenerated E G f).eval z * (compileGenerated E G g).eval z
        = f.eval (projCombined z) * g.eval (projCombined z) ∧ _
      exact ⟨by rw [hef.1, heg.1], ⟨(hef.2), (heg.2)⟩⟩
  | inv f ih =>
      intro z hz hreg
      have he := ih z hz hreg.1
      show ((compileGenerated E G f).eval z)⁻¹ = (f.eval (projCombined z))⁻¹ ∧ _
      exact ⟨by rw [he.1], ⟨he.2, by rw [he.1]; exact hreg.2⟩⟩
  | differentiate j f ih =>
      intro z hz hreg
      have he := ih z hz hreg
      have hTA : ∀ (k : Fin E.callCount),
          AnalyticOnNhd ℝ ((renamedCalls extra E k).primitive.kernel.transfer)
            ((renamedCalls extra E k).primitive.kernel.domain) :=
        fun k => (E.call k).primitive.kernel.transfer_analytic
      have hFdiff : DifferentiableAt ℝ (compileGenerated E G f).eval z :=
        formalDerivative_differentiable _ z (fun k _ => hTA k) he.2
      have hR7bval := formalDerivative_eval (compileGenerated E G f)
        (Fin.castAdd 0 j) z (fun k _ => hTA k) he.2
      have hfdiff : DifferentiableAt ℝ f.eval (projCombined z) :=
        (OpenSystem.Expression.analyticAt_eval f (projCombined z)
          hz.1 hreg).differentiableAt
      have hprojd : DifferentiableAt ℝ (fun y => projCombined y) z :=
        differentiableAt_pi.mpr (fun k =>
          ((ContinuousLinearMap.proj (Fin.castAdd 0 k) :
            Space ((a + n + extra) + 0) →L[ℝ] ℝ).differentiableAt))
      have hdom_open : IsOpen (projCombined ⁻¹' G.domain) :=
        IsOpen.preimage projCombined_continuous
          (OpenSystem.Generated.isOpen_domain G)
      have hreg_ev : ∀ᶠ y in 𝓝 z, f.RegularAt (projCombined y) := by
        have hbase : ∀ᶠ y in 𝓝 (projCombined z),
            S.original extra y ∈ S.domain ∧ f.RegularAt y :=
          OpenSystem.Expression.eventually_regular f (projCombined z)
            hz.1 hreg
        have hpull := Tendsto.eventually projCombined_continuous.continuousAt hbase
        exact hpull.mono (fun y hy => hy.2)
      have hEq : (compileGenerated E G f).eval =ᶠ[𝓝 z]
          (fun y => f.eval (projCombined y)) := by
        show ∀ᶠ y in 𝓝 z, (compileGenerated E G f).eval y
          = f.eval (projCombined y)
        have hmem : projCombined ⁻¹' G.domain ∈ 𝓝 z :=
          hdom_open.mem_nhds hz
        filter_upwards [hmem, hreg_ev] with y hymem hyreg using
          (ih y hymem hyreg).1
      have hFeq : fderiv ℝ (compileGenerated E G f).eval z
          = fderiv ℝ (fun y => f.eval (projCombined y)) z :=
        Filter.EventuallyEq.fderiv_eq hEq
      have hchain : fderiv ℝ (fun y => f.eval (projCombined y)) z
          = (fderiv ℝ f.eval (projCombined z)).comp
            (fderiv ℝ (fun y => projCombined y) z) := by
        show fderiv ℝ ((f.eval) ∘ (fun y => projCombined y)) z = _
        exact fderiv_comp z hfdiff hprojd
      show (formalDerivative (compileGenerated E G f) (Fin.castAdd 0 j)).eval z
        = fderiv ℝ f.eval (projCombined z) (Pi.single j 1) ∧ _
      have heval : (formalDerivative (compileGenerated E G f) (Fin.castAdd 0 j)).eval z
          = fderiv ℝ f.eval (projCombined z) (Pi.single j 1) := by
        rw [← hR7bval, hFeq, hchain, ContinuousLinearMap.comp_apply]
        congr 1
        exact projCombined_fderiv_dir j z
      exact ⟨heval, formalDerivative_regular _ _ _ he.2⟩

/-- Residual assembly: cleared data over the trivial graph. -/
theorem residualCompilation_proof :
    Hilbert16.TerminalRecords.ResidualCompilationStatement := by
  classical
  intro a n m extra S E G
  refine ⟨trivialEnlargedGraph (a + n + extra), fun _ => Set.mem_univ _, ?_⟩
  -- Residual call/equation data:
  let call : Fin E.callCount → PrimitiveCall ((a + n + extra) + 0) :=
    fun j => renameCall (E.call j) (embedOriginal extra)
  let le : ℕ := G.equations.length
  let equationCount : ℕ := m + le
  let equation : Fin (m + le) → TerminalExpression call := fun i =>
    Sum.elim (fun j => renameExpression (embedOriginal extra) (E.equation j))
      (fun j => compileGenerated E G (G.equations.get j))
      (finSumFinEquiv.symm i)
  have eq_inl : ∀ (e : Fin m), equation (finSumFinEquiv (Sum.inl e))
      = (renameExpression (embedOriginal extra) (E.equation e) :
        TerminalExpression
          (fun j => renameCall (E.call j) (embedOriginal extra))) := by
    intro e
    show Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have eq_inr : ∀ (g : Fin le), equation (finSumFinEquiv (Sum.inr g))
      = (compileGenerated E G (G.equations.get g) :
        TerminalExpression
          (fun j => renameCall (E.call j) (embedOriginal extra))) := by
    intro g
    show Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr g))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  -- Domain: retained generated domain through the projection:
  let domain : Set (Space ((a + n + extra) + 0)) := projCombined ⁻¹' G.domain
  have hdom_open : IsOpen domain :=
    IsOpen.preimage projCombined_continuous
      (OpenSystem.Generated.isOpen_domain G)
  -- Regularity of every residual on the domain:
  have hregular : ∀ z ∈ domain, ∀ j, (equation j).RegularAt z := by
    intro z hz j
    match hi : finSumFinEquiv.symm j with
    | Sum.inl e =>
        have hjj : j = finSumFinEquiv (Sum.inl e) := by
          rw [← hi]
          exact (finSumFinEquiv.apply_symm_apply j).symm
        rw [hjj, eq_inl]
        have hy : S.original extra (projCombined z) ∈ S.domain := hz.1
        have hemb : (fun k => z ((embedOriginal extra) k))
            = S.original extra (projCombined z) :=
          embedOriginal_original z
        rw [renameExpression_regular, hemb]
        exact E.equation_regular _ hy e
    | Sum.inr g =>
        have hjj : j = finSumFinEquiv (Sum.inr g) := by
          rw [← hi]
          exact (finSumFinEquiv.apply_symm_apply j).symm
        rw [hjj, eq_inr]
        have hzmem : projCombined z ∈ G.domain := hz
        have hreg : (G.equations.get g).RegularAt (projCombined z) :=
          hzmem.2.1 _ (List.get_mem _ _)
        exact (compileGenerated_forward E G _ z hzmem hreg).2
  -- Retains the generated domain:
  have hretains : ∀ z ∈ domain, (fun j => z (Fin.castAdd 0 j)) ∈ G.domain := by
    intro z hz
    show projCombined z ∈ G.domain
    exact hz
  -- Zero germs match generated zeros on the full neighborhood:
  have hzero : ∀ (sequence : ℕ → Space (a + n + extra))
      (subsequence : ℕ → ℕ),
      (∀ q, sequence (subsequence q) ∈ (trivialEnlargedGraph (a + n + extra)).base) →
      ∀ q, ∃ U : Set (Space ((a + n + extra) + 0)),
        IsOpen U ∧
          Fin.append (sequence (subsequence q))
            ((trivialEnlargedGraph (a + n + extra)).branch
              (sequence (subsequence q))) ∈ U ∧
          ∀ z ∈ U, (z ∈ domain ∧ ∀ j, (equation j).eval z = 0) ↔
            z ∈ (fun x => Fin.append x
              ((trivialEnlargedGraph (a + n + extra)).branch x)) ''
              (G.zeros ∩ (trivialEnlargedGraph (a + n + extra)).base) := by
    intro sequence subsequence _ q
    refine ⟨Set.univ, isOpen_univ, trivial, fun z _ => ?_⟩
    constructor
    · intro h
      obtain ⟨hdom, hvanish⟩ := h
      have hzmem : projCombined z ∈ G.domain := hdom
      -- Every E-lift vanishes:
      have hElift : ∀ j : Fin m,
          (renameExpression (embedOriginal extra) (E.equation j)).eval z = 0 := by
        intro j
        have := hvanish (finSumFinEquiv (Sum.inl j))
        rw [eq_inl] at this
        exact this
      -- Every compiled generated equation vanishes:
      have hGcomp : ∀ g : Fin le,
          (compileGenerated E G (G.equations.get g)).eval z = 0 := by
        intro g
        have := hvanish (finSumFinEquiv (Sum.inr g))
        rw [eq_inr] at this
        exact this
      -- Original tuple is a generated zero:
      have hSeq : S.equation (S.original extra (projCombined z)) = 0 := by
        funext j
        have hy : S.original extra (projCombined z) ∈ S.domain := hzmem.1
        have hemb : (fun k => z ((embedOriginal extra) k))
            = S.original extra (projCombined z) :=
          embedOriginal_original z
        have := hElift j
        rw [renameExpression_eval, hemb] at this
        rw [← congrFun (E.equation_identity _ hy) j] at this
        exact this
      have hGeq : ∀ e ∈ G.equations, e.eval (projCombined z) = 0 := by
        intro e he
        obtain ⟨g, rfl⟩ := List.mem_iff_get.mp he
        have hreg : (G.equations.get g).RegularAt (projCombined z) :=
          hzmem.2.1 _ (List.get_mem _ _)
        have := (compileGenerated_forward E G _ z hzmem hreg).1
        rw [hGcomp g] at this
        exact this.symm
      refine ⟨projCombined z, ⟨⟨hzmem, hSeq, hGeq⟩, Set.mem_univ _⟩, ?_⟩
      -- z is the appended image of its projection:
      show Fin.append (projCombined z) 0 = z
      exact appendProjCombined z
    · intro h
      rcases h with ⟨x, hxmem, rfl⟩
      obtain ⟨⟨hdmem, hseq0, hgeq0⟩, -⟩ := hxmem
      simp only []
      have hbr : ∀ y, (trivialEnlargedGraph (a + n + extra)).branch y = 0 :=
        fun y => rfl
      simp only [hbr]
      -- x ∈ G.zeros: z = append x 0 lies in domain with vanishing residuals
      have hxdom : projCombined (Fin.append x 0) ∈ G.domain := by
        rw [projAppendCombined]
        exact hdmem
      have hzmem : (Fin.append x 0) ∈ domain := hxdom
      constructor
      · exact hzmem
      · intro j
        match hi : finSumFinEquiv.symm j with
        | Sum.inl e =>
            have hjj : j = finSumFinEquiv (Sum.inl e) := by
              rw [← hi]
              exact (finSumFinEquiv.apply_symm_apply j).symm
            rw [hjj, eq_inl]
            have hy : S.original extra x ∈ S.domain := hdmem.1
            have hemb : (fun k => (Fin.append x 0) ((embedOriginal extra) k))
                = S.original extra (projCombined (Fin.append x 0)) :=
              embedOriginal_original _
            rw [renameExpression_eval, hemb]
            have hproj : S.original extra (projCombined (Fin.append x 0))
                = S.original extra x := by
              rw [projAppendCombined]
            rw [hproj]
            exact (congrFun (E.equation_identity _ hy) e).symm.trans
              (congrFun hseq0 e)
        | Sum.inr g =>
            have hjj : j = finSumFinEquiv (Sum.inr g) := by
              rw [← hi]
              exact (finSumFinEquiv.apply_symm_apply j).symm
            rw [hjj, eq_inr]
            have hreg : (G.equations.get g).RegularAt
                (projCombined (Fin.append x 0)) := by
              rw [projAppendCombined]
              exact hdmem.2.1 _ (List.get_mem _ _)
            have hid := (compileGenerated_forward E G _ _ hxdom hreg).1
            have h0 : (G.equations.get g).eval x = 0 := hgeq0 _ (List.get_mem _ _)
            rw [projAppendCombined] at hid
            exact hid.trans h0
  exact ⟨E.callCount, call, m + le, equation, domain, hdom_open, hregular,
    hretains, hzero⟩

#print axioms residualCompilation_proof

/-- Regularity at a point gives kernel-domain membership for every used call,
by induction on expressions. -/
theorem terminalExpression_usedCalls_regular {D calls : ℕ}
    {P : Fin calls → PrimitiveCall D} (e : TerminalExpression P)
    (x : Space D) (j : Fin calls) :
    j ∈ e.usedCalls → e.RegularAt x →
    (P j).arguments x ∈ (P j).primitive.kernel.domain := by
  induction e with
  | constant c => intro hj _; exact (Finset.notMem_empty j hj).elim
  | coordinate j' => intro hj _; exact (Finset.notMem_empty j hj).elim
  | primitive j' word =>
      intro hj hreg
      obtain rfl := Finset.mem_singleton.mp hj
      exact hreg
  | affineExponential c a => intro hj _; exact (Finset.notMem_empty j hj).elim
  | rationalPower j' q => intro hj _; exact (Finset.notMem_empty j hj).elim
  | add f g ihf ihg =>
      intro hj hreg
      rcases Finset.mem_union.mp hj with hjf | hjg
      · exact ihf hjf hreg.1
      · exact ihg hjg hreg.2
  | mul f g ihf ihg =>
      intro hj hreg
      rcases Finset.mem_union.mp hj with hjf | hjg
      · exact ihf hjf hreg.1
      · exact ihg hjg hreg.2
  | inv f ih =>
      intro hj hreg
      exact ih hj hreg.1
  | analytic a op args ih =>
      intro hj hreg
      obtain ⟨k, _, hjk⟩ := Finset.mem_biUnion.mp hj
      exact ih k hjk (hreg.1 k)

/-- Per-kernel argument regularity at total zeros. -/
theorem kernelArgumentRegular_proof :
    Hilbert16.TerminalRecords.KernelArgumentRegularStatement := by
  intro a n m extra S E G sequence hzero j hj q
  have hdom : S.original extra (sequence q) ∈ S.domain := (hzero q).1.1
  rcases Finset.mem_union.mp hj with heq | hmargin
  · obtain ⟨e, _, hje⟩ := Finset.mem_biUnion.mp heq
    exact terminalExpression_usedCalls_regular _ _ _ hje
      (E.equation_regular _ hdom e)
  · obtain ⟨e, _, hje⟩ := Finset.mem_biUnion.mp hmargin
    exact terminalExpression_usedCalls_regular _ _ _ hje
      (E.margin_regular _ hdom e)

/-- Bounded corners persist along further subsequences. -/
theorem boundedCornerReindex_proof :
    Hilbert16.TerminalRecords.BoundedCornerReindexStatement := by
  intro a K words R sequence C σ hσ
  exact ⟨{
    limit := C.limit
    converges := C.converges.comp hσ.tendsto_atTop
    graph_analytic := C.graph_analytic
    primitive_extension := C.primitive_extension }⟩

/-- Divergent corners persist along further subsequences. -/
theorem divergentCornerReindex_proof :
    Hilbert16.TerminalRecords.DivergentCornerReindexStatement := by
  intro a K words R sequence C σ hσ
  exact ⟨{
    coordinate := C.coordinate
    diverges := C.diverges.comp hσ.tendsto_atTop }⟩

#print axioms kernelArgumentRegular_proof
#print axioms boundedCornerReindex_proof
#print axioms divergentCornerReindex_proof

/-- Every unbounded real sequence has a subsequence diverging in absolute
value to infinity, by successive threshold extraction. -/
theorem realDivergentSubsequence (y : ℕ → ℝ) (hub : ∀ B, ∃ n, B ≤ |y n|) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => |y (σ n)|) atTop atTop := by
  classical
  have hex : ∀ (N : ℕ) (B : ℝ), ∃ m, N < m ∧ B ≤ |y m| := by
    intro N B
    by_contra hcon
    push_neg at hcon
    -- hcon : ∀ m, N < m → |y m| < B; whole sequence bounded: contradiction.
    have hbdd : ∀ m, |y m| ≤ max B (∑ i ∈ Finset.range (N + 1), |y i|) := by
      intro m
      by_cases hm : m < N + 1
      · calc |y m| ≤ ∑ i ∈ Finset.range (N + 1), |y i| :=
              Finset.single_le_sum
                (fun (i : ℕ) (_ : i ∈ Finset.range (N + 1)) => abs_nonneg (y i))
                (Finset.mem_range.mpr hm)
          _ ≤ max B _ := le_max_right _ _
      · have : N < m := by omega
        exact le_of_lt (lt_of_lt_of_le (hcon m this) (le_max_left _ _))
    obtain ⟨m, hm⟩ := hub (max B (∑ i ∈ Finset.range (N + 1), |y i|) + 1)
    have := hbdd m
    linarith
  refine ⟨Nat.rec (motive := fun _ => ℕ) 0 (fun n prev => Nat.find (hex prev ((n : ℝ) + 1))), ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hrec : Nat.rec (motive := fun _ => ℕ) 0
        (fun n prev => Nat.find (hex prev ((n : ℝ) + 1))) (n + 1)
        = Nat.find (hex (Nat.rec (motive := fun _ => ℕ) 0
          (fun n prev => Nat.find (hex prev ((n : ℝ) + 1))) n) ((n : ℝ) + 1)) := rfl
    rw [hrec]
    exact (Nat.find_spec (hex _ _)).1
  · rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (Nat.ceil b + 1)] with n hn
    have hn1 : 1 ≤ n := by
      have h1 : ((Nat.ceil b + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : ((Nat.ceil b + 1 : ℕ) : ℝ) = ((Nat.ceil b : ℕ) : ℝ) + 1 := by
        norm_cast
      have h4 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h4
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hfind := Nat.find_spec (hex
      (Nat.rec (motive := fun _ => ℕ) 0
        (fun n prev => Nat.find (hex prev ((n : ℝ) + 1))) m) ((m : ℝ) + 1))
    -- hfind : prev < find ∧ (m+1 ≤ |y find|); σ (m+1) = find by rfl
    have hsig : Nat.rec (motive := fun _ => ℕ) 0
        (fun n prev => Nat.find (hex prev ((n : ℝ) + 1))) (m + 1)
        = Nat.find (hex
          (Nat.rec (motive := fun _ => ℕ) 0
            (fun n prev => Nat.find (hex prev ((n : ℝ) + 1))) m) ((m : ℝ) + 1)) := rfl
    rw [hsig]
    calc b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      _ ≤ ((m + 1 : ℕ) : ℝ) := by
          have hle : Nat.ceil b ≤ m + 1 := by omega
          exact_mod_cast hle
      _ = ((m : ℝ) + 1) := by norm_cast
      _ ≤ |y (Nat.find _)| := hfind.2

/-- Every sequence in finite dimension either has a convergent subsequence
or has one coordinate diverging in absolute value along a subsequence. -/
theorem enlargedDichotomy_proof :
    Hilbert16.TerminalRecords.EnlargedDichotomyStatement := by
  classical
  intro N Z
  by_cases hN : N = 0
  · subst hN
    refine Or.inl ⟨id, strictMono_id, Z 0, ?_⟩
    have hZ : Z = fun _ => Z 0 :=
      funext fun q => funext fun j => Fin.elim0 j
    rw [hZ]
    simpa using tendsto_const_nhds
  · by_cases hbdd : ∃ B, ∀ q, ‖Z q‖ ≤ B
    · obtain ⟨B, hB⟩ := hbdd
      obtain ⟨L, -, σ, hσ, hL⟩ := IsCompact.tendsto_subseq
        (isCompact_closedBall (0 : Space N) B)
        (fun q => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hB q)
      exact Or.inl ⟨σ, hσ, L, hL⟩
    · -- Unbounded: extract norm-divergent subsequence, then a coordinate.
      have hub : ∀ B, ∃ q, B ≤ |‖Z q‖| := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨B, hB⟩ := hcon
        exact hbdd ⟨B, fun q => by
          have hq := hB q
          rw [abs_of_nonneg (norm_nonneg _)] at hq
          exact le_of_lt hq⟩
      obtain ⟨σ, hσ, hdiv⟩ := realDivergentSubsequence (fun q => ‖Z q‖) hub
      have hcoord : ∃ c, ∀ B, ∃ n, B ≤ |Z (σ n) c| := by
        by_contra hcon
        push_neg at hcon
        choose Bc hBc using hcon
        -- hBc : ∀ (c) (n), |Z (σ n) c| < Bc c
        have hB : ∀ n, ‖Z (σ n)‖ ≤ ∑ i, |Bc i| := by
          intro n
          haveI hNN : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
          rw [pi_norm_le_iff_of_nonempty]
          intro b
          rw [Real.norm_eq_abs]
          calc |Z (σ n) b| ≤ Bc b := le_of_lt (hBc b n)
            _ ≤ |Bc b| := le_abs_self _
            _ ≤ ∑ i, |Bc i| := Finset.single_le_sum
              (fun (i : Fin N) (_ : i ∈ Finset.univ) => abs_nonneg (Bc i))
              (Finset.mem_univ b)
        have hev := hdiv.eventually (eventually_gt_atTop (∑ i, |Bc i|))
        obtain ⟨n, hn⟩ := hev.exists
        have habs : |‖Z (σ n)‖| = ‖Z (σ n)‖ :=
          abs_of_nonneg (norm_nonneg _)
        rw [habs] at hn
        have := hB n
        linarith
      obtain ⟨c, hc⟩ := hcoord
      obtain ⟨σ', hσ', hdiv'⟩ := realDivergentSubsequence (fun n => Z (σ n) c) hc
      exact Or.inr ⟨c, σ ∘ σ', (fun i k hik => hσ (hσ' hik)), hdiv'⟩

#print axioms enlargedDichotomy_proof

/-- Divergent assembly: cleared residuals plus a divergent coordinate give
the divergent terminal graph. -/
theorem divergentGraphAssembly_proof :
    Hilbert16.TerminalRecords.DivergentGraphAssemblyStatement := by
  intro a n m extra S E G sequence added graph D subsequence hσ hadm
    coordinate hdiv
  exact ⟨{
    added := added
    graph := graph
    subsequence := subsequence
    strictMono := hσ
    admissible := hadm
    callCount := D.callCount
    call := D.call
    equationCount := D.equationCount
    equation := D.equation
    domain := D.domain
    domain_open := D.domain_open
    regular := D.regular
    retains := D.retains
    zero_germ := D.zero_germ sequence subsequence hadm
    coordinate := coordinate
    diverges := hdiv
  }⟩

#print axioms divergentGraphAssembly_proof

/-- Convergent tails never diverge in absolute value at a fixed coordinate. -/
theorem convergentNotDivergent_proof :
    Hilbert16.TerminalRecords.ConvergentNotDivergentStatement := by
  intro N f L c hconv hdiv
  have hball : ∀ᶠ q in atTop, dist (f q) L < 1 :=
    hconv.eventually (Metric.ball_mem_nhds L one_pos)
  have hbdd : ∀ᶠ q in atTop, |f q c| ≤ ‖L‖ + 1 := by
    filter_upwards [hball] with q hq
    have h1 : ‖f q - L‖ < 1 := by simpa [dist_eq_norm] using hq
    have h2 : ‖f q‖ < ‖L‖ + 1 := by
      calc ‖f q‖ = ‖(f q - L) + L‖ := by congr 1; abel
        _ ≤ ‖f q - L‖ + ‖L‖ := norm_add_le _ _
        _ < 1 + ‖L‖ := by linarith
        _ = ‖L‖ + 1 := by ring
    calc |f q c| = ‖f q c‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mp le_rfl c
      _ ≤ ‖L‖ + 1 := le_of_lt h2
  have hev := hdiv.eventually (eventually_gt_atTop (‖L‖ + 1))
  obtain ⟨q, hq1, hq2⟩ := (hbdd.and hev).exists
  linarith

#print axioms convergentNotDivergent_proof

/-- Divergent-original branch: cleared residuals plus the divergent original
coordinate assemble to the divergent terminal graph. -/
theorem divergentBranch_proof {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra))
    (c : Fin (a + n + extra)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hdiv : Tendsto (fun q => |sequence (σ q) c|) atTop atTop) :
    Nonempty (Hilbert16.Blueprint.DivergentTerminalGraph G sequence) := by
  obtain ⟨graph, hbase, hD⟩ := residualCompilation_proof E G
  obtain ⟨D⟩ := hD
  refine divergentGraphAssembly_proof E D σ hσ (fun q => hbase _)
    (Fin.castAdd 0 c) ?_
  have hpoint : ∀ q, |(Fin.append (sequence (σ q))
      (graph.branch (sequence (σ q)))) (Fin.castAdd 0 c)|
      = |sequence (σ q) c| := by
    intro q
    congr 1
    exact Fin.append_left _ _ _
  simpa only [hpoint] using hdiv

#print axioms divergentBranch_proof

/-- Old-argument coordinate embedding for one used terminal call: kernel
slots followed by the original-tuple inclusion. -/
def callArgEmbed {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) :
    Fin (E.call j).argumentCount ↪ Fin (a + n + extra) :=
  (E.call j).slot.trans (Fin.castAddEmb extra)

/-- Old arguments read through the coordinate embedding. -/
theorem callArgEmbed_identity {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount)
    (x : Space (a + n + extra)) :
    (E.call j).arguments (S.original extra x) =
      fun i => x (callArgEmbed E j i) := by
  funext i
  rfl

/-- Enlarged coordinate embedding: old kernel arguments in the old block,
rewriting extras in the added block. -/
def liftEmbed {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) (rextra : ℕ) :
    Fin ((E.call j).argumentCount + rextra) →
      Fin ((a + n + extra) + rextra) :=
  Fin.addCases (fun i => Fin.castAdd rextra (callArgEmbed E j i))
    (fun k => Fin.natAdd (a + n + extra) k)

/-- Old-argument projection as a continuous linear map. -/
def callArgProj {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) :
    Space (a + n + extra) →L[ℝ] Space (E.call j).argumentCount :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (callArgEmbed E j i)

/-- Enlarged projection as a continuous linear map. -/
def liftEnlargedProj {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) (rextra : ℕ) :
    Space ((a + n + extra) + rextra) →L[ℝ]
      Space ((E.call j).argumentCount + rextra) :=
  ContinuousLinearMap.pi fun t =>
    ContinuousLinearMap.proj (liftEmbed E j rextra t)

/-- Kernel rewriting graphs lift along old-argument projections: the base
and ambient are continuous preimages, the branch and equations precompose
the kernel data with coordinate projections (hence analytic), and
tied/regular/unique transfer directly (the y-Jacobian sees only the kernel
equation with the old part fixed). -/
theorem liftedKernelGraph_proof :
    Hilbert16.TerminalRecords.LiftedKernelGraphStatement := by
  intro a n m extra S E G j _ R
  have hL : ∀ x : Space (a + n + extra),
      (callArgProj E j) x = (E.call j).arguments (S.original extra x) := by
    intro x
    funext i
    simp only [callArgProj, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
    exact (congrFun (callArgEmbed_identity E j x) i).symm
  have happend : ∀ (x : Space (a + n + extra)) (y : Space R.extra),
      (liftEnlargedProj E j R.extra) (Fin.append x y) =
        Fin.append ((callArgProj E j) x) y := by
    intro x y
    funext t
    refine Fin.addCases (fun i => ?_) (fun k => ?_) t
    · simp only [liftEnlargedProj, liftEmbed, callArgProj,
        Fin.addCases_left, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Fin.append_left]
    · simp only [liftEnlargedProj, liftEmbed, callArgProj,
        Fin.addCases_right, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Fin.append_right]
  refine ⟨{
    base := (callArgProj E j) ⁻¹' R.graph.base
    base_open := R.graph.base_open.preimage (callArgProj E j).continuous
    branch := fun x => R.graph.branch ((callArgProj E j) x)
    branch_analytic := R.graph.branch_analytic.comp
      ((callArgProj E j).analyticOnNhd _) (fun x hx => hx)
    equation := fun z => R.graph.equation ((liftEnlargedProj E j R.extra) z)
    ambient := (liftEnlargedProj E j R.extra) ⁻¹' R.graph.ambient
    ambient_open :=
      R.graph.ambient_open.preimage (liftEnlargedProj E j R.extra).continuous
    equation_analytic := R.graph.equation_analytic.comp
      ((liftEnlargedProj E j R.extra).analyticOnNhd _) (fun z hz => hz)
    tied := ?_
    regular := ?_
    unique := ?_
  }, ?_, ?_⟩
  · intro x hx
    have hX : (callArgProj E j) x ∈ R.graph.base := hx
    obtain ⟨hmem, h0⟩ := R.graph.tied ((callArgProj E j) x) hX
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage]
      rw [happend]
      exact hmem
    · show R.graph.equation ((liftEnlargedProj E j R.extra)
          (Fin.append x (R.graph.branch ((callArgProj E j) x)))) = 0
      rw [happend]
      exact h0
  · intro x hx
    have hX : (callArgProj E j) x ∈ R.graph.base := hx
    have h := R.graph.regular ((callArgProj E j) x) hX
    simp only [happend]
    exact h
  · intro x hx y hmem h0
    have hX : (callArgProj E j) x ∈ R.graph.base := hx
    have hmem' : Fin.append ((callArgProj E j) x) y ∈ R.graph.ambient := by
      have hmem2 : (liftEnlargedProj E j R.extra) (Fin.append x y) ∈
          R.graph.ambient := hmem
      rwa [happend] at hmem2
    have h0' : R.graph.equation (Fin.append ((callArgProj E j) x) y) = 0 := by
      have h02 : R.graph.equation
          ((liftEnlargedProj E j R.extra) (Fin.append x y)) = 0 := h0
      rwa [happend] at h02
    exact R.graph.unique ((callArgProj E j) x) hX y hmem' h0'
  · intro x
    simp only [Set.mem_preimage, hL]
  · intro x hx
    show R.graph.branch ((callArgProj E j) x) = _
    rw [hL x]

#print axioms liftedKernelGraph_proof

/-- Transport a terminal expression along a call-index embedding with
matching calls: only primitive leaves change index (words transfer along
the call agreement); all other constructors are same-dimension. -/
def transportCalls {callsA callsB D : ℕ} {PA : Fin callsA → PrimitiveCall D}
    {PB : Fin callsB → PrimitiveCall D} (σ : Fin callsA → Fin callsB)
    (h : ∀ j, PB (σ j) = PA j) : TerminalExpression PA → TerminalExpression PB
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .primitive j word =>
    .primitive (σ j) (cast (congrArg (fun P => List (Fin P.argumentCount)) (h j).symm) word)
  | .affineExponential c a => .affineExponential c a
  | .rationalPower j q => .rationalPower j q
  | .add f g => .add (transportCalls σ h f) (transportCalls σ h g)
  | .mul f g => .mul (transportCalls σ h f) (transportCalls σ h g)
  | .inv f => .inv (transportCalls σ h f)
  | .analytic a op args => .analytic a op (fun k => transportCalls σ h (args k))

/-- Transported expressions evaluate identically. -/
theorem transportCalls_eval {callsA callsB D : ℕ}
    {PA : Fin callsA → PrimitiveCall D} {PB : Fin callsB → PrimitiveCall D}
    (σ : Fin callsA → Fin callsB) (h : ∀ j, PB (σ j) = PA j)
    (e : TerminalExpression PA) (x : Space D) :
    (transportCalls σ h e).eval x = e.eval x := by
  induction e with
  | constant c => rfl
  | coordinate j => rfl
  | primitive j word =>
    simp only [transportCalls, TerminalExpression.eval]
    congr 1
    · exact congrArg PrimitiveCall.argumentCount (h j)
    · exact cast_heq _ _
    · congr
      all_goals (first | exact h j | exact congrArg _ (h j) | rfl)
    · congr
      all_goals (first | exact h j | exact congrArg _ (h j) | rfl)
  | affineExponential c a => rfl
  | rationalPower j q => rfl
  | add f g ihf ihg =>
    show (transportCalls σ h f).eval x + (transportCalls σ h g).eval x
      = f.eval x + g.eval x
    rw [ihf, ihg]
  | mul f g ihf ihg =>
    show (transportCalls σ h f).eval x * (transportCalls σ h g).eval x
      = f.eval x * g.eval x
    rw [ihf, ihg]
  | inv f ih =>
    show ((transportCalls σ h f).eval x)⁻¹ = (f.eval x)⁻¹
    rw [ih]
  | analytic a op args ih =>
    show op.value (fun k => (transportCalls σ h (args k)).eval x)
      = op.value (fun k => (args k).eval x)
    congr 1
    funext k
    exact ih k

/-- Transported expressions are regular at exactly the same points. -/
theorem transportCalls_regular {callsA callsB D : ℕ}
    {PA : Fin callsA → PrimitiveCall D} {PB : Fin callsB → PrimitiveCall D}
    (σ : Fin callsA → Fin callsB) (h : ∀ j, PB (σ j) = PA j)
    (e : TerminalExpression PA) (x : Space D) :
    (transportCalls σ h e).RegularAt x ↔ e.RegularAt x := by
  induction e with
  | constant c => exact Iff.rfl
  | coordinate j => exact Iff.rfl
  | primitive j word =>
    simp only [transportCalls, TerminalExpression.RegularAt]
    rw [h j]
  | affineExponential c a => exact Iff.rfl
  | rationalPower j q => exact Iff.rfl
  | add f g ihf ihg =>
    show _ ∧ _ ↔ _ ∧ _
    rw [ihf, ihg]
  | mul f g ihf ihg =>
    show _ ∧ _ ↔ _ ∧ _
    rw [ihf, ihg]
  | inv f ih =>
    show _ ∧ _ ≠ _ ↔ _ ∧ _ ≠ _
    rw [ih, transportCalls_eval]
  | analytic a op args ih =>
    show ((∀ k, (transportCalls σ h (args k)).RegularAt x)
        ∧ ((fun k => (transportCalls σ h (args k)).eval x)
          ∈ Metric.ball op.center op.radius))
      ↔ ((∀ k, (args k).RegularAt x)
        ∧ ((fun k => (args k).eval x) ∈ Metric.ball op.center op.radius))
    have heval : ∀ k, (transportCalls σ h (args k)).eval x
        = (args k).eval x :=
      fun k => transportCalls_eval σ h (args k) x
    simp only [heval]
    constructor
    · intro hreg
      exact ⟨fun k => (ih k).mp (hreg.1 k), hreg.2⟩
    · intro hreg
      exact ⟨fun k => (ih k).mpr (hreg.1 k), hreg.2⟩

#print axioms transportCalls_eval
#print axioms transportCalls_regular

/-- The enlarged index map is injective: old-block images stay below the
split while new-block images lie at/above it, by coordinate values. -/
theorem liftEmbed_injective {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) (rextra : ℕ) :
    Function.Injective (liftEmbed (extra := extra) E j rextra) := by
  intro t₁ t₂ h
  revert h
  refine Fin.addCases (fun i₁ => ?_) (fun k₁ => ?_) t₁
  · intro h
    revert h
    refine Fin.addCases (fun i₂ => ?_) (fun k₂ => ?_) t₂
    · intro h
      simp only [liftEmbed, Fin.addCases_left, Fin.addCases_right] at h
      have hval := congrArg Fin.val h
      simp only [Fin.coe_castAdd] at hval
      have hemb : callArgEmbed E j i₁ = callArgEmbed E j i₂ :=
        Fin.ext hval
      have hinj := (callArgEmbed E j).injective hemb
      rw [hinj]
    · intro h
      simp only [liftEmbed, Fin.addCases_left, Fin.addCases_right] at h
      have hval := congrArg Fin.val h
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hval
      have hlt := (callArgEmbed (extra := extra) E j i₁).2
      have hfalse : False := by omega
      exact hfalse.elim
  · intro h
    revert h
    refine Fin.addCases (fun i₂ => ?_) (fun k₂ => ?_) t₂
    · intro h
      simp only [liftEmbed, Fin.addCases_left, Fin.addCases_right] at h
      have hval := congrArg Fin.val h
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hval
      have hlt := (callArgEmbed (extra := extra) E j i₂).2
      have hfalse : False := by omega
      exact hfalse.elim
    · intro h
      simp only [liftEmbed, Fin.addCases_left, Fin.addCases_right] at h
      have hval := congrArg Fin.val h
      simp only [Fin.coe_natAdd] at hval
      have hkk : k₁.val = k₂.val := by omega
      have hkk' : k₁ = k₂ := Fin.ext hkk
      rw [hkk']

/-- Old-block embedding into the combined tuple. -/
def embBranchE {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (rextra : ℕ) :
    Fin (a + n) ↪ Fin ((a + n + extra) + rextra) :=
  (Fin.castAddEmb extra).trans (Fin.castAddEmb rextra)

/-- Sum embedding for the branch call family. -/
def embBranchR {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) (rextra : ℕ) :
    Fin ((E.call j).argumentCount + rextra) ↪
      Fin ((a + n + extra) + rextra) :=
  ⟨liftEmbed (extra := extra) E j rextra,
    liftEmbed_injective (extra := extra) E j rextra⟩

/-- The sum embedding acts blockwise on old indices. -/
theorem embBranchR_old {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) (rextra : ℕ)
    (i : Fin (E.call j).argumentCount) :
    (embBranchR (extra := extra) E j rextra) (Fin.castAdd rextra i) =
      Fin.castAdd rextra (callArgEmbed (extra := extra) E j i) := by
  show liftEmbed (extra := extra) E j rextra (Fin.castAdd rextra i) = _
  simp only [liftEmbed, Fin.addCases_left]

/-- The sum embedding acts blockwise on new indices. -/
theorem embBranchR_new {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (j : Fin E.callCount) (rextra : ℕ)
    (k : Fin rextra) :
    (embBranchR (extra := extra) E j rextra) (Fin.natAdd _ k) =
      Fin.natAdd (a + n + extra) k := by
  show liftEmbed (extra := extra) E j rextra (Fin.natAdd _ k) = _
  simp only [liftEmbed, Fin.addCases_right]

/-- Combined call family for branch residuals: retained terminal calls in
the old block, rewriting calls in the enlarged block. -/
def branchCallSum {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))) :
    Fin (E.callCount + R.callCount) →
      PrimitiveCall ((a + n + extra) + R.extra) :=
  Fin.addCases
    (fun j' => renameCall (E.call j') (embBranchE E R.extra))
    (fun k => renameCall (R.call k) (embBranchR (extra := extra) E j R.extra))

/-- The old part of the combined family is the renamed terminal call. -/
theorem branchFamE {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (j' : Fin E.callCount) :
    branchCallSum E G j R (Fin.castAdd R.callCount j') =
      renameCall (E.call j') (embBranchE E R.extra) := by
  simp only [branchCallSum, Fin.addCases_left]

/-- The new part of the combined family is the renamed rewriting call. -/
theorem branchFamR {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (k : Fin R.callCount) :
    branchCallSum E G j R (Fin.natAdd E.callCount k) =
      renameCall (R.call k) (embBranchR (extra := extra) E j R.extra) := by
  simp only [branchCallSum, Fin.addCases_right]

/-- Old-tuple projection from a combined point. -/
def oldPartBranch {N : ℕ} (rextra : ℕ) (z : Space (N + rextra)) : Space N :=
  fun k => z (Fin.castAdd rextra k)

/-- Added-block projection from a combined point. -/
def newPartBranch {N : ℕ} (rextra : ℕ) (z : Space (N + rextra)) :
    Space rextra :=
  fun k => z (Fin.natAdd N k)

/-- Old-tuple projection is continuous. -/
theorem oldPartBranch_continuous {N : ℕ} (rextra : ℕ) :
    Continuous (oldPartBranch (N := N) rextra) :=
  continuous_pi fun k => continuous_apply _

/-- Appending the two projections recovers the combined point. -/
theorem combinedSplitBranch {N : ℕ} (rextra : ℕ)
    (z : Space (N + rextra)) :
    Fin.append (oldPartBranch rextra z) (newPartBranch rextra z) = z := by
  refine funext (Fin.addCases (fun k => ?_) (fun k => ?_))
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

/-- Retained original coordinates through the branch embedding. -/
theorem embBranchE_original {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (z : Space ((a + n + extra) + R.extra)) :
    (fun k => z ((embBranchE E R.extra) k)) =
      S.original extra (oldPartBranch R.extra z) := by
  funext k
  show z ((embBranchE E R.extra) k)
    = (oldPartBranch R.extra z) (Fin.castAdd extra k)
  show z ((embBranchE E R.extra) k)
    = z (Fin.castAdd R.extra (Fin.castAdd extra k))
  congr 1

/-- The enlarged projection acts blockwise on appended points. -/
theorem liftEnlargedProj_append {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (x : Space (a + n + extra)) (y : Space R.extra) :
    (liftEnlargedProj (extra := extra) E j R.extra) (Fin.append x y) =
      Fin.append ((callArgProj E j) x) y := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun k => ?_) t
  · simp only [liftEnlargedProj, liftEmbed, callArgProj,
      Fin.addCases_left, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Fin.append_left]
  · simp only [liftEnlargedProj, liftEmbed, callArgProj,
      Fin.addCases_right, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Fin.append_right]

/-- Rewriting-block coordinates read through the enlarged projection. -/
theorem liftProj_identity {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (z : Space ((a + n + extra) + R.extra)) :
    (fun t => z ((embBranchR (extra := extra) E j R.extra) t)) =
      (liftEnlargedProj (extra := extra) E j R.extra) z := by
  funext t
  show z (liftEmbed (extra := extra) E j R.extra t) = _
  simp only [liftEnlargedProj, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]

/-- The old-tuple projection sends basis directions to basis directions. -/
theorem oldPartBranch_fderiv_dir {N : ℕ} (rextra : ℕ) (j : Fin N)
    (z : Space (N + rextra)) :
    fderiv ℝ (fun (z : Space (N + rextra)) (k : Fin N) => z (Fin.castAdd rextra k)) z
      (Pi.single (Fin.castAdd rextra j) 1) = Pi.single j 1 := by
  funext k
  have hcoord : fderiv ℝ (fun z : Space (N + rextra) => z (Fin.castAdd rextra k)) z
      = (ContinuousLinearMap.proj (Fin.castAdd rextra k) :
        Space (N + rextra) →L[ℝ] ℝ) := by
    have hPi : (fun z : Space (N + rextra) => z (Fin.castAdd rextra k))
        = ⇑(ContinuousLinearMap.proj (Fin.castAdd rextra k) :
          Space (N + rextra) →L[ℝ] ℝ) := by
      funext y
      rfl
    rw [hPi]
    exact ContinuousLinearMap.fderiv _
  have hcompk : (fderiv ℝ (fun (z : Space (N + rextra)) (k : Fin N) => z (Fin.castAdd rextra k)) z
      (Pi.single (Fin.castAdd rextra j) 1)) k
      = fderiv ℝ (fun z : Space (N + rextra) => z (Fin.castAdd rextra k)) z
        (Pi.single (Fin.castAdd rextra j) 1) :=
    fderiv_pi_component _ _ _ k (fun k => ((ContinuousLinearMap.proj
      (Fin.castAdd rextra k) : Space (N + rextra) →L[ℝ] ℝ)).differentiableAt)
  rw [hcompk, hcoord]
  show ((ContinuousLinearMap.proj (Fin.castAdd rextra k) :
      Space (N + rextra) →L[ℝ] ℝ))
      (Pi.single (Fin.castAdd rextra j) 1) = Pi.single (M := fun _ : Fin N => ℝ) j 1 k
  have hsingle : ((ContinuousLinearMap.proj (Fin.castAdd rextra k) :
      Space (N + rextra) →L[ℝ] ℝ)) (Pi.single (Fin.castAdd rextra j) 1)
      = Pi.single (M := fun _ : Fin (N + rextra) => ℝ) (Fin.castAdd rextra j) 1
        (Fin.castAdd rextra k) :=
    ContinuousLinearMap.proj_apply _ _
  rw [hsingle]
  simp only [Pi.single_apply, Fin.castAdd_inj]

/-- Compiling generated expressions to terminal expressions over the
branch call family: old equations and margins through the retained
terminal system (transported to the old block), differentiation through
formal derivatives. -/
def compileGeneratedBranch {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))) :
    OpenSystem.Expression S extra → TerminalExpression (branchCallSum E G j R)
  | .constant c => .constant c
  | .coordinate k => .coordinate (Fin.castAdd R.extra k)
  | .equation e' => transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
      (renameExpression (embBranchE E R.extra) (E.equation e'))
  | .margin e' => transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
      (renameExpression (embBranchE E R.extra) (E.margin e'))
  | .add f g => .add (compileGeneratedBranch E G j R f)
      (compileGeneratedBranch E G j R g)
  | .mul f g => .mul (compileGeneratedBranch E G j R f)
      (compileGeneratedBranch E G j R g)
  | .inv f => .inv (compileGeneratedBranch E G j R f)
  | .differentiate k f =>
      formalDerivative (compileGeneratedBranch E G j R f) (Fin.castAdd R.extra k)

/-- Old part of an appended combined point. -/
theorem oldPartBranch_append {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (x : Space (a + n + extra)) (y : Space R.extra) :
    oldPartBranch R.extra (Fin.append x y) = x := by
  funext k
  exact Fin.append_left _ _ _

/-- Branch residuals: E-equation lifts, G-expression compilations, and the
renamed exact graph equations, over the combined call family. -/
def branchEquation {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))) :
    Fin (m + (G.equations.length + R.extra)) →
      TerminalExpression (branchCallSum E G j R) :=
  Fin.addCases
    (fun e => transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
      (renameExpression (embBranchE E R.extra) (E.equation e)))
    (Fin.addCases
      (fun g => compileGeneratedBranch E G j R (G.equations.get g))
      (fun k => transportCalls (Fin.natAdd E.callCount) (branchFamR E G j R)
        (renameExpression (embBranchR (extra := extra) E j R.extra)
          (R.graph_expression k))))

/-- E-group residual access. -/
theorem branchEq_E {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (e : Fin m) :
    branchEquation E G j R (Fin.castAdd _ e) =
      transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
        (renameExpression (embBranchE E R.extra) (E.equation e)) := by
  simp only [branchEquation, Fin.addCases_left]

/-- G-group residual access. -/
theorem branchEq_G {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (g : Fin G.equations.length) :
    branchEquation E G j R (Fin.natAdd m (Fin.castAdd R.extra g)) =
      compileGeneratedBranch E G j R (G.equations.get g) := by
  simp only [branchEquation, Fin.addCases_right, Fin.addCases_left]

/-- R-group residual access. -/
theorem branchEq_R {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (k : Fin R.extra) :
    branchEquation E G j R (Fin.natAdd m (Fin.natAdd _ k)) =
      transportCalls (Fin.natAdd E.callCount) (branchFamR E G j R)
        (renameExpression (embBranchR (extra := extra) E j R.extra)
          (R.graph_expression k)) := by
  simp only [branchEquation, Fin.addCases_right, Fin.addCases_right]

/-- Branch residual domain: generated domain, kernel ambient, and lifted
base through the old projection. -/
def branchDomain {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (graph : RegularGraph (a + n + extra) R.extra) :
    Set (Space ((a + n + extra) + R.extra)) :=
  (oldPartBranch R.extra ⁻¹' G.domain) ∩
    ((liftEnlargedProj (extra := extra) E j R.extra) ⁻¹' R.graph.ambient) ∩
      (oldPartBranch R.extra ⁻¹' graph.base)

/-- The branch domain is open. -/
theorem branchDomain_open {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (graph : RegularGraph (a + n + extra) R.extra) :
    IsOpen (branchDomain E G j R graph) := by
  simp only [branchDomain]
  exact (((OpenSystem.Generated.isOpen_domain G).preimage
      (oldPartBranch_continuous R.extra)).inter
    ((R.graph.ambient_open.preimage
      (liftEnlargedProj (extra := extra) E j R.extra).continuous))).inter
    (graph.base_open.preimage (oldPartBranch_continuous R.extra))

/-- Branch-call kernels all have analytic transfers (both blocks). -/
theorem branchCallSmooth {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (k' : Fin (E.callCount + R.callCount)) :
    AnalyticOnNhd ℝ ((branchCallSum E G j R k').primitive.kernel.transfer)
      ((branchCallSum E G j R k').primitive.kernel.domain) := by
  refine Fin.addCases (fun j' => ?_) (fun k => ?_) k'
  · show AnalyticOnNhd ℝ
        ((branchCallSum E G j R) (Fin.castAdd R.callCount j')).primitive.kernel.transfer
        _
    rw [branchFamE]
    exact (E.call j').primitive.kernel.transfer_analytic
  · show AnalyticOnNhd ℝ
        ((branchCallSum E G j R) (Fin.natAdd E.callCount k)).primitive.kernel.transfer
        _
    rw [branchFamR]
    exact (R.call k).primitive.kernel.transfer_analytic

/-- Forward compilation over the branch family: at regular domain points,
compiled residuals evaluate to the original generated values and stay
regular. -/
theorem compileGeneratedBranch_forward {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (j : Fin E.callCount)
    (R : KernelJetRewriting (E.call j).primitive.kernel
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder)))
    (e : OpenSystem.Expression S extra)
    (z : Space ((a + n + extra) + R.extra))
    (hz : oldPartBranch R.extra z ∈ G.domain)
    (hreg : e.RegularAt (oldPartBranch R.extra z)) :
    (compileGeneratedBranch E G j R e).eval z = e.eval (oldPartBranch R.extra z) ∧
    (compileGeneratedBranch E G j R e).RegularAt z := by
  revert z hz hreg
  induction e with
  | constant c =>
      intro z hz hreg
      exact ⟨rfl, trivial⟩
  | coordinate k =>
      intro z hz hreg
      show z (Fin.castAdd R.extra k) = (oldPartBranch R.extra z) k ∧ _
      exact ⟨rfl, trivial⟩
  | equation e' =>
      intro z hz hreg
      have hy : S.original extra (oldPartBranch R.extra z) ∈ S.domain := hz.1
      have hemb : (fun k => z ((embBranchE E R.extra) k))
          = S.original extra (oldPartBranch R.extra z) :=
        embBranchE_original E G j R z
      have heval : (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
            (renameExpression (embBranchE E R.extra) (E.equation e'))).eval z
          = S.equation (S.original extra (oldPartBranch R.extra z)) e' := by
        rw [transportCalls_eval, renameExpression_eval, hemb]
        exact (congrFun (E.equation_identity _ hy) e').symm
      have hreg' : (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
            (renameExpression (embBranchE E R.extra) (E.equation e'))).RegularAt z := by
        rw [transportCalls_regular, renameExpression_regular, hemb]
        exact E.equation_regular _ hy e'
      show (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
          (renameExpression (embBranchE E R.extra) (E.equation e'))).eval z
          = S.equation (S.original extra (oldPartBranch R.extra z)) e' ∧ _
      exact ⟨heval, hreg'⟩
  | margin e' =>
      intro z hz hreg
      have hy : S.original extra (oldPartBranch R.extra z) ∈ S.domain := hz.1
      have hemb : (fun k => z ((embBranchE E R.extra) k))
          = S.original extra (oldPartBranch R.extra z) :=
        embBranchE_original E G j R z
      have heval : (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
            (renameExpression (embBranchE E R.extra) (E.margin e'))).eval z
          = S.margin e' (S.original extra (oldPartBranch R.extra z)) := by
        rw [transportCalls_eval, renameExpression_eval, hemb]
        exact (E.margin_identity _ hy e').symm
      have hreg' : (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
            (renameExpression (embBranchE E R.extra) (E.margin e'))).RegularAt z := by
        rw [transportCalls_regular, renameExpression_regular, hemb]
        exact E.margin_regular _ hy e'
      show (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
          (renameExpression (embBranchE E R.extra) (E.margin e'))).eval z
          = S.margin e' (S.original extra (oldPartBranch R.extra z)) ∧ _
      exact ⟨heval, hreg'⟩
  | add f g ihf ihg =>
      intro z hz hreg
      have hef := ihf z hz hreg.1
      have heg := ihg z hz hreg.2
      show (compileGeneratedBranch E G j R f).eval z
          + (compileGeneratedBranch E G j R g).eval z
        = f.eval (oldPartBranch R.extra z) + g.eval (oldPartBranch R.extra z) ∧ _
      exact ⟨by rw [hef.1, heg.1], ⟨(hef.2), (heg.2)⟩⟩
  | mul f g ihf ihg =>
      intro z hz hreg
      have hef := ihf z hz hreg.1
      have heg := ihg z hz hreg.2
      show (compileGeneratedBranch E G j R f).eval z
          * (compileGeneratedBranch E G j R g).eval z
        = f.eval (oldPartBranch R.extra z) * g.eval (oldPartBranch R.extra z) ∧ _
      exact ⟨by rw [hef.1, heg.1], ⟨(hef.2), (heg.2)⟩⟩
  | inv f ih =>
      intro z hz hreg
      have he := ih z hz hreg.1
      show ((compileGeneratedBranch E G j R f).eval z)⁻¹
        = (f.eval (oldPartBranch R.extra z))⁻¹ ∧ _
      exact ⟨by rw [he.1], ⟨he.2, by rw [he.1]; exact hreg.2⟩⟩
  | differentiate k f ih =>
      intro z hz hreg
      have he := ih z hz hreg
      have hTA : ∀ (k' : Fin (E.callCount + R.callCount)),
          AnalyticOnNhd ℝ ((branchCallSum E G j R k').primitive.kernel.transfer)
            ((branchCallSum E G j R k').primitive.kernel.domain) :=
        fun k' => branchCallSmooth E G j R k'
      have hFdiff : DifferentiableAt ℝ (compileGeneratedBranch E G j R f).eval z :=
        formalDerivative_differentiable _ z (fun k _ => hTA k) he.2
      have hR7bval := formalDerivative_eval (compileGeneratedBranch E G j R f)
        (Fin.castAdd R.extra k) z (fun k _ => hTA k) he.2
      have hfdiff : DifferentiableAt ℝ f.eval (oldPartBranch R.extra z) :=
        (OpenSystem.Expression.analyticAt_eval f (oldPartBranch R.extra z)
          hz.1 hreg).differentiableAt
      have hprojd : DifferentiableAt ℝ (fun y => oldPartBranch R.extra y) z :=
        differentiableAt_pi.mpr (fun k =>
          ((ContinuousLinearMap.proj (Fin.castAdd R.extra k) :
            Space ((a + n + extra) + R.extra) →L[ℝ] ℝ).differentiableAt))
      have hdom_open : IsOpen (oldPartBranch R.extra ⁻¹' G.domain) :=
        IsOpen.preimage (oldPartBranch_continuous R.extra)
          (OpenSystem.Generated.isOpen_domain G)
      have hreg_ev : ∀ᶠ y in 𝓝 z, f.RegularAt (oldPartBranch R.extra y) := by
        have hbase : ∀ᶠ y in 𝓝 (oldPartBranch R.extra z),
            S.original extra y ∈ S.domain ∧ f.RegularAt y :=
          OpenSystem.Expression.eventually_regular f (oldPartBranch R.extra z)
            hz.1 hreg
        have hpull :=
          Tendsto.eventually (oldPartBranch_continuous R.extra).continuousAt hbase
        exact hpull.mono (fun y hy => hy.2)
      have hEq : (compileGeneratedBranch E G j R f).eval =ᶠ[𝓝 z]
          (fun y => f.eval (oldPartBranch R.extra y)) := by
        show ∀ᶠ y in 𝓝 z, (compileGeneratedBranch E G j R f).eval y
          = f.eval (oldPartBranch R.extra y)
        have hmem : oldPartBranch R.extra ⁻¹' G.domain ∈ 𝓝 z :=
          hdom_open.mem_nhds hz
        filter_upwards [hmem, hreg_ev] with y hymem hyreg using
          (ih y hymem hyreg).1
      have hFeq : fderiv ℝ (compileGeneratedBranch E G j R f).eval z
          = fderiv ℝ (fun y => f.eval (oldPartBranch R.extra y)) z :=
        Filter.EventuallyEq.fderiv_eq hEq
      have hchain : fderiv ℝ (fun y => f.eval (oldPartBranch R.extra y)) z
          = (fderiv ℝ f.eval (oldPartBranch R.extra z)).comp
            (fderiv ℝ (fun y => oldPartBranch R.extra y) z) := by
        show fderiv ℝ ((f.eval) ∘ (fun y => oldPartBranch R.extra y)) z = _
        exact fderiv_comp z hfdiff hprojd
      show (formalDerivative (compileGeneratedBranch E G j R f)
          (Fin.castAdd R.extra k)).eval z
        = fderiv ℝ f.eval (oldPartBranch R.extra z) (Pi.single k 1) ∧ _
      have heval : (formalDerivative (compileGeneratedBranch E G j R f)
          (Fin.castAdd R.extra k)).eval z
          = fderiv ℝ f.eval (oldPartBranch R.extra z) (Pi.single k 1) := by
        rw [← hR7bval, hFeq, hchain, ContinuousLinearMap.comp_apply]
        congr 1
        exact oldPartBranch_fderiv_dir R.extra k z
      exact ⟨heval, formalDerivative_regular _ _ _ he.2⟩

/-- Branch-divergent residuals: with the frozen exact
graph equations, a divergent kernel corner in the rewriting extra block
compiles, together with the retained old residuals, to the full divergent
terminal graph. -/
theorem branchDivergentResidual_proof :
    Hilbert16.TerminalRecords.BranchDivergentResidualStatement := by
  classical
  intro a n m extra S E G sequence hzero j hj R σ hσ hadm C j1 hj1
  obtain ⟨graph, hbase, hbranch⟩ := liftedKernelGraph_proof E G j hj R
  have hL : ∀ x : Space (a + n + extra),
      (callArgProj E j) x = (E.call j).arguments (S.original extra x) := by
    intro x
    funext i
    simp only [callArgProj, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
    exact (congrFun (callArgEmbed_identity (extra := extra) E j x) i).symm
  -- Regularity of every residual on the domain:
  have hregular : ∀ z ∈ branchDomain E G j R graph, ∀ q,
      (branchEquation E G j R q).RegularAt z := by
    intro z hz q
    refine Fin.addCases (fun e => ?_) (fun r => ?_) q
    · rw [branchEq_E]
      have hzG : oldPartBranch R.extra z ∈ G.domain := hz.1.1
      have hy : S.original extra (oldPartBranch R.extra z) ∈ S.domain := hzG.1
      have hemb : (fun k => z ((embBranchE E R.extra) k))
          = S.original extra (oldPartBranch R.extra z) :=
        embBranchE_original E G j R z
      rw [transportCalls_regular, renameExpression_regular, hemb]
      exact E.equation_regular _ hy e
    · refine Fin.addCases (fun g => ?_) (fun k => ?_) r
      · rw [branchEq_G]
        have hzG : oldPartBranch R.extra z ∈ G.domain := hz.1.1
        have hreg : (G.equations.get g).RegularAt (oldPartBranch R.extra z) :=
          hzG.2.1 _ (List.get_mem _ _)
        exact (compileGeneratedBranch_forward E G j R _ z hzG hreg).2
      · rw [branchEq_R]
        have hzA : (liftEnlargedProj (extra := extra) E j R.extra) z ∈
            R.graph.ambient := hz.1.2
        have hemb : (fun t => z ((embBranchR (extra := extra) E j R.extra) t)) =
            (liftEnlargedProj (extra := extra) E j R.extra) z :=
          liftProj_identity E G j R z
        rw [transportCalls_regular, renameExpression_regular, hemb]
        exact R.graph_regular _ hzA k
  -- Retains the generated domain:
  have hretains : ∀ z ∈ branchDomain E G j R graph,
      (fun k => z (Fin.castAdd R.extra k)) ∈ G.domain := by
    intro z hz
    show oldPartBranch R.extra z ∈ G.domain
    exact hz.1.1
  -- Zero germs match generated zeros on the full neighborhood:
  have hzero_germ : ∀ (sequence' : ℕ → Space (a + n + extra))
      (subsequence' : ℕ → ℕ),
      (∀ q, sequence' (subsequence' q) ∈ graph.base) →
      ∀ q, ∃ U : Set (Space ((a + n + extra) + R.extra)),
        IsOpen U ∧
          Fin.append (sequence' (subsequence' q))
            (graph.branch (sequence' (subsequence' q))) ∈ U ∧
          ∀ z ∈ U, (z ∈ branchDomain E G j R graph ∧
            ∀ q, (branchEquation E G j R q).eval z = 0) ↔
            z ∈ (fun x => Fin.append x (graph.branch x)) ''
              (G.zeros ∩ graph.base) := by
    intro sequence' subsequence' hadm' q
    refine ⟨Set.univ, isOpen_univ, trivial, fun z _ => ?_⟩
    constructor
    · intro hvan
      obtain ⟨hdom, hvanish⟩ := hvan
      have hzG : oldPartBranch R.extra z ∈ G.domain := hdom.1.1
      have hzA : (liftEnlargedProj (extra := extra) E j R.extra) z ∈
          R.graph.ambient := hdom.1.2
      have hzB : oldPartBranch R.extra z ∈ graph.base := hdom.2
      -- Every E-lift vanishes:
      have hElift : ∀ e : Fin m,
          (transportCalls (Fin.castAdd R.callCount) (branchFamE E G j R)
            (renameExpression (embBranchE E R.extra) (E.equation e))).eval z
            = 0 := by
        intro e
        have h0 := hvanish (Fin.castAdd _ e)
        rw [branchEq_E] at h0
        exact h0
      -- Every compiled generated equation vanishes:
      have hGcomp : ∀ g : Fin G.equations.length,
          (compileGeneratedBranch E G j R (G.equations.get g)).eval z
            = 0 := by
        intro g
        have h0 := hvanish (Fin.natAdd m (Fin.castAdd R.extra g))
        rw [branchEq_G] at h0
        exact h0
      -- Every renamed graph equation vanishes:
      have hRcomp : ∀ k : Fin R.extra,
          (transportCalls (Fin.natAdd E.callCount) (branchFamR E G j R)
            (renameExpression (embBranchR (extra := extra) E j R.extra)
              (R.graph_expression k))).eval z = 0 := by
        intro k
        have h0 := hvanish (Fin.natAdd m (Fin.natAdd _ k))
        rw [branchEq_R] at h0
        exact h0
      -- Original tuple is a generated zero:
      have hSeq : S.equation (S.original extra (oldPartBranch R.extra z)) = 0 := by
        funext e
        have hy : S.original extra (oldPartBranch R.extra z) ∈ S.domain :=
          hzG.1
        have hemb : (fun k => z ((embBranchE E R.extra) k))
            = S.original extra (oldPartBranch R.extra z) :=
          embBranchE_original E G j R z
        have h0 := hElift e
        rw [transportCalls_eval, renameExpression_eval, hemb] at h0
        rw [← congrFun (E.equation_identity _ hy) e] at h0
        exact h0
      have hGeq : ∀ e ∈ G.equations, e.eval (oldPartBranch R.extra z) = 0 := by
        intro e he
        obtain ⟨g, rfl⟩ := List.mem_iff_get.mp he
        have hreg : (G.equations.get g).RegularAt (oldPartBranch R.extra z) :=
          hzG.2.1 _ (List.get_mem _ _)
        have hfw := (compileGeneratedBranch_forward E G j R _ z hzG hreg).1
        have h0 := hGcomp g
        rw [h0] at hfw
        exact hfw.symm
      -- The kernel equation vanishes at the projected point:
      have hRvan : ∀ k : Fin R.extra,
          R.graph.equation ((liftEnlargedProj (extra := extra) E j R.extra) z) k
            = 0 := by
        intro k
        have h0 := hRcomp k
        rw [transportCalls_eval, renameExpression_eval,
          liftProj_identity E G j R z] at h0
        have hid := R.graph_identity _ hzA k
        rw [hid] at h0
        exact h0
      -- The projected old arguments lie in the kernel base:
      have hXbase : (callArgProj E j) (oldPartBranch R.extra z) ∈
          R.graph.base := by
        have hmem := (hbase (oldPartBranch R.extra z)).mp hzB
        rwa [← hL] at hmem
      -- Split the projected point along the kernel block:
      have hL2split : (liftEnlargedProj (extra := extra) E j R.extra) z =
          Fin.append ((callArgProj E j) (oldPartBranch R.extra z))
            (newPartBranch R.extra z) := by
        conv_lhs => rw [← combinedSplitBranch R.extra z]
        exact liftEnlargedProj_append E G j R _ _
      have h0fun : R.graph.equation
          ((liftEnlargedProj (extra := extra) E j R.extra) z) = 0 :=
        funext fun k => hRvan k
      have huniq := R.graph.unique _ hXbase _ (hL2split ▸ hzA) (hL2split ▸ h0fun)
      -- The new part equals the lifted branch:
      have hnew : newPartBranch R.extra z =
          graph.branch (oldPartBranch R.extra z) := by
        rw [hbranch _ hzB]
        exact huniq
      -- The old tuple with its branch gives the preimage point:
      have hzgraph : Fin.append (oldPartBranch R.extra z)
          (graph.branch (oldPartBranch R.extra z)) = z := by
        rw [← hnew]
        exact combinedSplitBranch R.extra z
      exact ⟨oldPartBranch R.extra z, ⟨⟨hzG, hSeq, hGeq⟩, hzB⟩, hzgraph⟩
    · intro hmem
      rcases hmem with ⟨x, hxmem, rfl⟩
      obtain ⟨⟨hdmem, hseq0, hgeq0⟩, hxbase⟩ := hxmem
      have hxR : (E.call j).arguments (S.original extra x) ∈ R.graph.base :=
        (hbase x).mp hxbase
      have hLx : (callArgProj E j) x =
          (E.call j).arguments (S.original extra x) := hL x
      have hzA' : Fin.append ((E.call j).arguments (S.original extra x))
          (R.graph.branch ((E.call j).arguments (S.original extra x))) ∈
          R.graph.ambient :=
        (R.graph.tied _ hxR).1
      have htied2 : R.graph.equation (Fin.append
          ((E.call j).arguments (S.original extra x))
          (R.graph.branch ((E.call j).arguments (S.original extra x)))) = 0 :=
        (R.graph.tied _ hxR).2
      have hL2pt : (liftEnlargedProj (extra := extra) E j R.extra)
          (Fin.append x (graph.branch x)) = Fin.append
          ((E.call j).arguments (S.original extra x))
          (R.graph.branch ((E.call j).arguments (S.original extra x))) := by
        simp only [liftEnlargedProj_append E G j R, hbranch x hxbase, hLx]
      have hxdom : oldPartBranch R.extra (Fin.append x (graph.branch x)) ∈
          G.domain := by
        rw [oldPartBranch_append E G j R]
        exact hdmem
      constructor
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · show oldPartBranch R.extra (Fin.append x (graph.branch x)) ∈ G.domain
          exact hxdom
        · show (liftEnlargedProj (extra := extra) E j R.extra)
              (Fin.append x (graph.branch x)) ∈ R.graph.ambient
          rw [hL2pt]
          exact hzA'
        · show oldPartBranch R.extra (Fin.append x (graph.branch x)) ∈ graph.base
          rw [oldPartBranch_append E G j R]
          exact hxbase
      · intro q
        refine Fin.addCases (fun e => ?_) (fun r => ?_) q
        · rw [branchEq_E]
          have hy : S.original extra x ∈ S.domain := hdmem.1
          have hemb : (fun k => (Fin.append x (graph.branch x))
              ((embBranchE E R.extra) k))
              = S.original extra (oldPartBranch R.extra
                (Fin.append x (graph.branch x))) :=
            embBranchE_original E G j R _
          rw [transportCalls_eval, renameExpression_eval, hemb]
          have hproj : S.original extra (oldPartBranch R.extra
              (Fin.append x (graph.branch x))) = S.original extra x := by
            rw [oldPartBranch_append E G j R]
          rw [hproj]
          exact (congrFun (E.equation_identity _ hy) e).symm.trans
            (congrFun hseq0 e)
        · refine Fin.addCases (fun g => ?_) (fun k => ?_) r
          · rw [branchEq_G]
            have hreg : (G.equations.get g).RegularAt
                (oldPartBranch R.extra (Fin.append x (graph.branch x))) := by
              rw [oldPartBranch_append E G j R]
              exact hdmem.2.1 _ (List.get_mem _ _)
            have hid := (compileGeneratedBranch_forward E G j R _
              _ hxdom hreg).1
            have h0 : (G.equations.get g).eval x = 0 :=
              hgeq0 _ (List.get_mem _ _)
            rw [oldPartBranch_append E G j R] at hid
            exact hid.trans h0
          · rw [branchEq_R]
            rw [transportCalls_eval, renameExpression_eval,
              liftProj_identity E G j R _]
            rw [hL2pt, R.graph_identity _ hzA' k]
            exact congrFun htied2 k
  -- Assemble cleared residuals over the lifted graph:
  have hD : Nonempty (ClearedResidualData E G R.extra graph) := by
    exact ⟨E.callCount + R.callCount, branchCallSum E G j R,
      m + (G.equations.length + R.extra), branchEquation E G j R,
      branchDomain E G j R graph, branchDomain_open E G j R graph,
      hregular, hretains, hzero_germ⟩
  obtain ⟨D⟩ := hD
  -- Admissibility transports along the lifted base:
  have hadm' : ∀ q, sequence (σ q) ∈ graph.base :=
    fun q => (hbase _).mpr (hadm q)
  -- The divergent extra coordinate survives:
  have hdiv' : Tendsto (fun q => |(Fin.append (sequence (σ q))
      (graph.branch (sequence (σ q)))) (Fin.natAdd (a + n + extra) j1)|)
      atTop atTop := by
    have hC := C.diverges
    rw [hj1] at hC
    have heq : (fun q => |(Fin.append
        ((E.call j).arguments (S.original extra (sequence (σ q))))
        (R.graph.branch ((E.call j).arguments (S.original extra (sequence (σ q))))))
        (Fin.natAdd _ j1)|)
        = (fun q => |(Fin.append (sequence (σ q))
          (graph.branch (sequence (σ q)))) (Fin.natAdd (a + n + extra) j1)|) := by
      funext q
      simp only [Fin.append_right]
      rw [hbranch _ ((hbase _).mpr (hadm q))]
    rwa [heq] at hC
  exact divergentGraphAssembly_proof E D σ hσ hadm'
    (Fin.natAdd (a + n + extra) j1) hdiv'

#print axioms branchDivergentResidual_proof

end Hilbert16.TerminalRecords

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Bounded assembly: projected limit, retained rewritings, reindexed
per-kernel bounded corners. -/
theorem boundedCornerAssembly_proof :
    Hilbert16.TerminalRecords.BoundedCornerAssemblyStatement := by
  classical
  intro a n m extra S E G sequence hzero R σ hσ hadm corners σ' hσ' L hL
  have reindex : ∀ (j : Fin E.callCount) (hj : j ∈ E.usedCalls),
      Nonempty
        (Hilbert16.Blueprint.BoundedKernelCorner (R j hj)
          (fun q =>
            Fin.append
              ((E.call j).arguments
                (S.original extra (sequence ((σ ∘ σ') q))))
              ((R j hj).graph.branch
                ((E.call j).arguments
                  (S.original extra (sequence ((σ ∘ σ') q))))))) := by
    intro j hj
    obtain ⟨C⟩ := corners j hj
    exact ⟨{
      limit := C.limit
      converges := C.converges.comp hσ'.tendsto_atTop
      graph_analytic := C.graph_analytic
      primitive_extension := C.primitive_extension
    }⟩
  exact ⟨{
    subsequence := σ ∘ σ'
    strictMono := fun i j hij => hσ (hσ' hij)
    originalLimit := L
    original_converges := hL
    domain := fun q => (hzero ((σ ∘ σ') q)).1
    rewriting := fun j hj => R j hj
    admitted := fun j hj q => hadm j hj (σ' q)
    bounded := fun j hj => reindex j hj
  }⟩

#print axioms boundedCornerAssembly_proof

end Hilbert16.Blueprint.Packages

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Every enlarged index lies in the old block or the added block, by
coordinate value. -/
theorem finOldExtraSplit {p q : ℕ} (c : Fin (p + q)) :
    (∃ j0 : Fin p, c = Fin.castAdd q j0) ∨
      (∃ j1 : Fin q, c = Fin.natAdd p j1) := by
  by_cases h : c.val < p
  · refine Or.inl ⟨⟨c.val, h⟩, ?_⟩
    apply Fin.ext
    simp [Fin.coe_castAdd]
  · refine Or.inr ⟨⟨c.val - p, by have h2 := c.2; omega⟩, ?_⟩
    apply Fin.ext
    simp only [Fin.coe_natAdd]
    omega

end Hilbert16.TerminalRecords

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

end Hilbert16.Blueprint.Packages
