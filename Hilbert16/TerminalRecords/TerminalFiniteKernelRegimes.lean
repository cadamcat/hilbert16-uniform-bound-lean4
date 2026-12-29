import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalRecords.RegimeStatements
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Matching.ExpressionRegularity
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

end Hilbert16.TerminalRecords

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

end Hilbert16.Blueprint.Packages

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

end Hilbert16.TerminalRecords

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

end Hilbert16.Blueprint.Packages
