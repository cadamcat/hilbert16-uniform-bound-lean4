import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Analytic calculus of terminal expressions

Terminal expressions are analytic at their regular points, and regularity is an open
condition. Their independent-coordinate partial derivatives are again terminal expressions:
derivatives of primitive calls are further independent jets of the same primitive, and
derivatives of bounded analytic operations are bounded analytic operations on the same ball.
Finite sums, products and determinants of terminal expressions are terminal expressions.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Independent jets of a function analytic on an open set are analytic there. -/
theorem analyticOnNhd_independentJet {n : ℕ} (word : List (Fin n)) {f : Space n → ℝ}
    {s : Set (Space n)} (hs : IsOpen s) (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (independentJet word f) s := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      dsimp [independentJet]
      have hderiv : AnalyticOnNhd ℝ (fun x => fderiv ℝ (independentJet rest f) x) s :=
        ih.fderiv_of_isOpen hs
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp_analyticOnNhd hderiv

/-- The partial derivative of a bounded analytic operation, on the same ball. -/
def BoundedAnalyticOperation.partialOp {a : ℕ} (op : BoundedAnalyticOperation a) (l : Fin a) :
    BoundedAnalyticOperation a where
  center := op.center
  radius := op.radius
  radius_positive := op.radius_positive
  value := fun u => fderiv ℝ op.value u (Pi.single l 1)
  analytic := by
    intro u hu
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))).analyticAt _ |>.comp
      ((op.analytic.fderiv) u hu)

variable {D calls : ℕ} {P : Fin calls → PrimitiveCall D}

/-- A finite sum of terminal expressions. -/
def terminalSum : List (TerminalExpression P) → TerminalExpression P
  | [] => .constant 0
  | e :: es => .add e (terminalSum es)

/-- A finite product of terminal expressions. -/
def terminalProd : List (TerminalExpression P) → TerminalExpression P
  | [] => .constant 1
  | e :: es => .mul e (terminalProd es)

theorem eval_terminalSum (l : List (TerminalExpression P)) (x : Space D) :
    (terminalSum l).eval x = (l.map fun e => e.eval x).sum := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [terminalSum, TerminalExpression.eval, List.sum_cons, ih]

theorem regularAt_terminalSum (l : List (TerminalExpression P)) (x : Space D) :
    (terminalSum l).RegularAt x ↔ ∀ e ∈ l, e.RegularAt x := by
  induction l with
  | nil => simp [terminalSum, TerminalExpression.RegularAt]
  | cons e es ih => simp [terminalSum, TerminalExpression.RegularAt, ih]

theorem eval_terminalProd (l : List (TerminalExpression P)) (x : Space D) :
    (terminalProd l).eval x = (l.map fun e => e.eval x).prod := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [terminalProd, TerminalExpression.eval, List.prod_cons, ih]

theorem regularAt_terminalProd (l : List (TerminalExpression P)) (x : Space D) :
    (terminalProd l).RegularAt x ↔ ∀ e ∈ l, e.RegularAt x := by
  induction l with
  | nil => simp [terminalProd, TerminalExpression.RegularAt]
  | cons e es ih => simp [terminalProd, TerminalExpression.RegularAt, ih]

/-- The Leibniz determinant of a square array of terminal expressions. -/
def terminalDet {m : ℕ} (A : Fin m → Fin m → TerminalExpression P) : TerminalExpression P :=
  terminalSum ((Finset.univ : Finset (Equiv.Perm (Fin m))).toList.map fun σ =>
    .mul (.constant ((Equiv.Perm.sign σ : ℤ) : ℝ))
      (terminalProd ((List.finRange m).map fun r => A (σ r) r)))

theorem eval_terminalDet {m : ℕ} (A : Fin m → Fin m → TerminalExpression P) (x : Space D) :
    (terminalDet A).eval x = (Matrix.of fun r s => (A r s).eval x).det := by
  classical
  let f : Equiv.Perm (Fin m) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, (A (σ r) r).eval x
  calc
    (terminalDet A).eval x = (Finset.univ.toList.map f).sum := by
      rw [terminalDet, eval_terminalSum]
      apply congrArg List.sum
      simp only [List.map_map, Function.comp_apply]
      apply List.map_congr_left
      intro σ hσ
      change ((TerminalExpression.constant _).mul
        (terminalProd ((List.finRange m).map fun r => A (σ r) r))).eval x = f σ
      simp only [f, TerminalExpression.eval, eval_terminalProd, List.map_map,
        Function.comp_apply]
      apply congrArg (fun z : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * z)
      apply congrArg List.prod
      apply List.map_congr_left
      intro r hr
      rfl
    _ = ∑ σ : Equiv.Perm (Fin m), f σ := by
      change (Finset.univ.val.toList.map f).sum = _
      rw [Multiset.sum_map_toList, ← Finset.sum_eq_multiset_sum]
    _ = (Matrix.of fun r s => (A r s).eval x).det := by
      rw [Matrix.det_apply']
      simp [f, Matrix.of_apply]

theorem regularAt_terminalDet {m : ℕ} (A : Fin m → Fin m → TerminalExpression P) (x : Space D)
    (h : ∀ r s, (A r s).RegularAt x) : (terminalDet A).RegularAt x := by
  classical
  rw [terminalDet, regularAt_terminalSum]
  intro e he
  rcases List.mem_map.mp he with ⟨σ, hσ, rfl⟩
  change True ∧ (terminalProd _).RegularAt x
  constructor
  · trivial
  · rw [regularAt_terminalProd]
    intro r hr
    rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
    exact h (σ s) s

namespace TerminalExpression

private theorem regularAt_eventually_analyticAt (e : TerminalExpression P) :
    ∀ x, e.RegularAt x →
      (∀ᶠ y in 𝓝 x, e.RegularAt y) ∧ AnalyticAt ℝ e.eval x := by
  induction e with
  | constant c =>
      intro x hx
      exact ⟨Eventually.of_forall fun _ => trivial, analyticAt_const⟩
  | coordinate j =>
      intro x hx
      let coord : Space D →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hcoord : AnalyticAt ℝ (fun y : Space D => y j) x := by
        apply (coord.analyticAt x).congr
        filter_upwards [] with y
        simp [coord, ContinuousLinearMap.proj_apply]
      exact ⟨Eventually.of_forall fun _ => trivial,
        by simpa [TerminalExpression.eval] using hcoord⟩
  | primitive j word =>
      intro x hx
      let K := (P j).primitive.kernel
      let arg : Space D →L[ℝ] Space (P j).argumentCount :=
        ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj ((P j).slot l)
      have harg (y : Space D) : arg y = (P j).arguments y := by
        funext l
        rfl
      have hxarg : arg x ∈ K.domain := by
        rw [harg]
        exact hx
      have hdomain : IsOpen (arg ⁻¹' K.domain) := K.domain_open.preimage arg.continuous
      have hregularArg : ∀ᶠ y in 𝓝 x, arg y ∈ K.domain := hdomain.mem_nhds hxarg
      have hregular : ∀ᶠ y in 𝓝 x, (P j).arguments y ∈ K.domain := by
        filter_upwards [hregularArg] with y hy
        simpa [harg y] using hy
      have hjet : AnalyticOnNhd ℝ (independentJet word K.transfer) K.domain :=
        analyticOnNhd_independentJet word K.domain_open K.transfer_analytic
      have hjetx := hjet (arg x) hxarg
      refine ⟨hregular, ?_⟩
      have hcomp := hjetx.comp (arg.analyticAt x)
      apply hcomp.congr
      filter_upwards [] with y
      simp [TerminalExpression.eval, harg, K]
  | affineExponential c a =>
      intro x hx
      let linear : Space D →L[ℝ] ℝ :=
        ∑ j : Fin D, a j • (ContinuousLinearMap.proj j)
      have hlinear (y : Space D) : linear y = ∑ j, a j * y j := by
        simp [linear, smul_eq_mul]
      have harg : AnalyticAt ℝ (fun y : Space D => c + linear y) x :=
        analyticAt_const.add (linear.analyticAt x)
      refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
      have hcomp := analyticAt_rexp.comp harg
      apply hcomp.congr
      filter_upwards [] with y
      simp [TerminalExpression.eval, hlinear]
  | rationalPower j q =>
      intro x hx
      let coord : Space D →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hpositive : ∀ᶠ t : ℝ in 𝓝 (x j), 0 < t := isOpen_Ioi.mem_nhds hx
      have hpowEq :
          (fun t : ℝ => Real.exp (Real.log t * (q : ℝ))) =ᶠ[𝓝 (x j)]
            (fun t => Real.rpow t (q : ℝ)) := by
        filter_upwards [hpositive] with t ht
        exact (Real.rpow_def_of_pos ht _).symm
      have hlog : AnalyticAt ℝ (fun t : ℝ => Real.log t) (x j) := analyticAt_log hx
      have hmul : AnalyticAt ℝ (fun t : ℝ => Real.log t * (q : ℝ)) (x j) :=
        hlog.mul analyticAt_const
      have hpow : AnalyticAt ℝ (fun t : ℝ => Real.rpow t (q : ℝ)) (x j) :=
        (analyticAt_rexp.comp hmul).congr hpowEq
      have hdomain : IsOpen {y : Space D | 0 < y j} :=
        isOpen_Ioi.preimage coord.continuous
      refine ⟨?_, ?_⟩
      · change {y : Space D | 0 < y j} ∈ 𝓝 x
        exact hdomain.mem_nhds hx
      · have hcoord : AnalyticAt ℝ (fun y : Space D => y j) x := by
          apply (coord.analyticAt x).congr
          filter_upwards [] with y
          simp [coord, ContinuousLinearMap.proj_apply]
        have hcomp : AnalyticAt ℝ
            (fun y : Space D => Real.rpow (y j) (q : ℝ)) x :=
          AnalyticAt.comp (g := fun t : ℝ => Real.rpow t (q : ℝ))
            (f := fun y : Space D => y j) hpow hcoord
        simpa [TerminalExpression.eval] using hcomp
  | add f g ihf ihg =>
      intro x hx
      obtain ⟨hf, hg⟩ := hx
      obtain ⟨hef, haf⟩ := ihf x hf
      obtain ⟨heg, hag⟩ := ihg x hg
      refine ⟨?_, haf.add hag⟩
      filter_upwards [hef, heg] with y hyf hyg
      exact ⟨hyf, hyg⟩
  | mul f g ihf ihg =>
      intro x hx
      obtain ⟨hf, hg⟩ := hx
      obtain ⟨hef, haf⟩ := ihf x hf
      obtain ⟨heg, hag⟩ := ihg x hg
      refine ⟨?_, haf.mul hag⟩
      filter_upwards [hef, heg] with y hyf hyg
      exact ⟨hyf, hyg⟩
  | inv f ih =>
      intro x hx
      obtain ⟨hf, hne⟩ := hx
      obtain ⟨hef, haf⟩ := ih x hf
      refine ⟨?_, haf.inv hne⟩
      filter_upwards [hef, haf.continuousAt.eventually_ne hne] with y hy hny
      exact ⟨hy, hny⟩
  | analytic a op args ih =>
      intro x hx
      obtain ⟨hregularArgs, hball⟩ := hx
      let argsEval : Space D → Space a := fun y l => (args l).eval y
      have hargsAnalytic : AnalyticAt ℝ argsEval x :=
        AnalyticAt.pi fun l => (ih l x (hregularArgs l)).2
      have hargsRegular : ∀ᶠ y in 𝓝 x, ∀ l, (args l).RegularAt y :=
        Filter.eventually_all.2 fun l => (ih l x (hregularArgs l)).1
      have hballOpen : IsOpen (Metric.ball op.center op.radius) := Metric.isOpen_ball
      have hargsBall : ∀ᶠ y in 𝓝 x, argsEval y ∈ Metric.ball op.center op.radius :=
        hargsAnalytic.continuousAt.preimage_mem_nhds (hballOpen.mem_nhds hball)
      have hlarge : argsEval x ∈ Metric.ball op.center (2 * op.radius) := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hball
        nlinarith [op.radius_positive]
      refine ⟨?_, ?_⟩
      · filter_upwards [hargsRegular, hargsBall] with y hyreg hyball
        exact ⟨hyreg, hyball⟩
      · have hopen := op.analytic (argsEval x) hlarge
        have hcomp := hopen.comp hargsAnalytic
        apply hcomp.congr
        filter_upwards [] with y
        rfl

/-- Regularity is an open condition. -/
theorem eventually_regularAt (e : TerminalExpression P) {x : Space D} (h : e.RegularAt x) :
    ∀ᶠ y in 𝓝 x, e.RegularAt y := by
  exact (regularAt_eventually_analyticAt e x h).1

/-- A terminal expression is analytic at each of its regular points. -/
theorem analyticAt_eval (e : TerminalExpression P) {x : Space D} (h : e.RegularAt x) :
    AnalyticAt ℝ e.eval x := by
  exact (regularAt_eventually_analyticAt e x h).2

/-- The symbolic partial derivative in one independent coordinate. -/
def partialDeriv (i : Fin D) : TerminalExpression P → TerminalExpression P
  | .constant _ => .constant 0
  | .coordinate j => .constant (if j = i then 1 else 0)
  | .primitive j word => terminalSum ((List.finRange (P j).argumentCount).map fun l =>
      if (P j).slot l = i then .primitive j (l :: word) else .constant 0)
  | .affineExponential c a => .mul (.constant (a i)) (.affineExponential c a)
  | .rationalPower j q =>
      if j = i then .mul (.constant (q : ℝ)) (.rationalPower j (q - 1)) else .constant 0
  | .add f g => .add (partialDeriv i f) (partialDeriv i g)
  | .mul f g => .add (.mul (partialDeriv i f) g) (.mul f (partialDeriv i g))
  | .inv f => .mul (.constant (-1)) (.mul (partialDeriv i f) (.mul (.inv f) (.inv f)))
  | .analytic a op args => terminalSum ((List.finRange a).map fun l =>
      .mul (.analytic a (BoundedAnalyticOperation.partialOp op l) args) (partialDeriv i (args l)))

private theorem regularAt_partialDeriv_aux (e : TerminalExpression P) (i : Fin D) :
    ∀ x, e.RegularAt x → (partialDeriv i e).RegularAt x := by
  induction e with
  | constant c =>
      intro x hx
      trivial
  | coordinate j =>
      intro x hx
      trivial
  | primitive j word =>
      intro x hx
      change (terminalSum ((List.finRange (P j).argumentCount).map fun l =>
        if (P j).slot l = i then .primitive j (l :: word) else .constant 0)).RegularAt x
      rw [regularAt_terminalSum]
      intro term hterm
      rcases List.mem_map.mp hterm with ⟨l, hl, rfl⟩
      by_cases hslot : (P j).slot l = i
      · simpa [hslot, TerminalExpression.RegularAt] using hx
      · simp [hslot, TerminalExpression.RegularAt]
  | affineExponential c a =>
      intro x hx
      exact ⟨trivial, trivial⟩
  | rationalPower j q =>
      intro x hx
      by_cases hji : j = i
      · simpa [partialDeriv, hji, TerminalExpression.RegularAt] using
          (show 0 < x j from hx)
      · simp [partialDeriv, hji, TerminalExpression.RegularAt]
  | add f g ihf ihg =>
      intro x hx
      rcases hx with ⟨hf, hg⟩
      simpa [partialDeriv, TerminalExpression.RegularAt] using
        And.intro (ihf x hf) (ihg x hg)
  | mul f g ihf ihg =>
      intro x hx
      rcases hx with ⟨hf, hg⟩
      simp only [partialDeriv, TerminalExpression.RegularAt]
      exact ⟨⟨ihf x hf, hg⟩, ⟨hf, ihg x hg⟩⟩
  | inv f ih =>
      intro x hx
      rcases hx with ⟨hf, hne⟩
      change True ∧ ((partialDeriv i f).RegularAt x ∧
        ((TerminalExpression.inv f).RegularAt x ∧ (TerminalExpression.inv f).RegularAt x))
      exact ⟨trivial,
        ⟨ih x hf, ⟨⟨hf, hne⟩, ⟨hf, hne⟩⟩⟩⟩
  | analytic a op args ih =>
      intro x hx
      rcases hx with ⟨hargs, hball⟩
      change (terminalSum ((List.finRange a).map fun l =>
        .mul (.analytic a (BoundedAnalyticOperation.partialOp op l) args)
          (partialDeriv i (args l)))).RegularAt x
      rw [regularAt_terminalSum]
      intro term hterm
      rcases List.mem_map.mp hterm with ⟨l, hl, rfl⟩
      change (TerminalExpression.analytic a (BoundedAnalyticOperation.partialOp op l) args).RegularAt x ∧
        (partialDeriv i (args l)).RegularAt x
      exact ⟨⟨hargs, hball⟩, ih l x (hargs l)⟩

theorem regularAt_partialDeriv (e : TerminalExpression P) (i : Fin D) {x : Space D}
    (h : e.RegularAt x) : (partialDeriv i e).RegularAt x := by
  exact regularAt_partialDeriv_aux e i x h

private theorem pi_eq_sum_single {a : ℕ} (v : Space a) :
    (∑ l : Fin a, v l • Pi.single l (1 : ℝ)) = v := by
  funext k
  simp [Pi.single_apply, eq_comm]

private theorem eval_partialDeriv_aux (e : TerminalExpression P) (i : Fin D) :
    ∀ x, e.RegularAt x →
      (partialDeriv i e).eval x = fderiv ℝ e.eval x (Pi.single i 1) := by
  induction e with
  | constant c =>
      intro x hx
      simp [partialDeriv, TerminalExpression.eval, fderiv_const]
  | coordinate j =>
      intro x hx
      have hid : DifferentiableAt ℝ (id : Space D → Space D) x := differentiableAt_id
      change (TerminalExpression.constant (if j = i then 1 else 0)).eval x =
        fderiv ℝ (fun y : Space D => id y j) x (Pi.single i 1)
      rw [fderiv_apply hid j]
      simp [TerminalExpression.eval, fderiv_id, Pi.single_apply, eq_comm]
  | primitive j word =>
      intro x hx
      let K := (P j).primitive.kernel
      let arg : Space D →L[ℝ] Space (P j).argumentCount :=
        ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj ((P j).slot l)
      have hargEq (y : Space D) : arg y = (P j).arguments y := by
        funext l
        rfl
      have hxarg : arg x ∈ K.domain := by
        rw [hargEq]
        exact hx
      have hjet : AnalyticAt ℝ (independentJet word K.transfer) (arg x) :=
        analyticOnNhd_independentJet word K.domain_open K.transfer_analytic (arg x) hxarg
      have hjetDiff := hjet.differentiableAt
      have hargDiff := arg.differentiableAt (x := x)
      have hchain :
          fderiv ℝ (TerminalExpression.primitive j word).eval x (Pi.single i 1) =
            (fderiv ℝ (independentJet word K.transfer) (arg x))
              (arg (Pi.single i 1)) := by
        have heval : (TerminalExpression.primitive j word).eval =
            independentJet word K.transfer ∘ arg := by
          funext y
          simp [TerminalExpression.eval, hargEq, K]
        rw [heval, fderiv_comp x hjetDiff hargDiff]
        rw [(arg.hasFDerivAt.fderiv (x := x))]
        rfl
      let dG : Space (P j).argumentCount →L[ℝ] ℝ :=
        fderiv ℝ (independentJet word K.transfer) (arg x)
      have hcoef (l : Fin (P j).argumentCount) :
          arg (Pi.single i (1 : ℝ)) l = if (P j).slot l = i then 1 else 0 := by
        simp [arg, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          Pi.single_apply]
      have hargDir : arg (Pi.single i (1 : ℝ)) =
          ∑ l : Fin (P j).argumentCount,
            (if (P j).slot l = i then (1 : ℝ) else 0) • Pi.single l (1 : ℝ) := by
        calc
          arg (Pi.single i (1 : ℝ)) =
              ∑ l : Fin (P j).argumentCount,
                arg (Pi.single i (1 : ℝ)) l • Pi.single l (1 : ℝ) :=
                  (pi_eq_sum_single (arg (Pi.single i (1 : ℝ)))).symm
          _ = _ := by simp_rw [hcoef]
      have hlinear : dG (arg (Pi.single i (1 : ℝ))) =
          ∑ l : Fin (P j).argumentCount,
            if (P j).slot l = i then dG (Pi.single l (1 : ℝ)) else 0 := by
        rw [hargDir, map_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [map_smul]
        by_cases hs : (P j).slot l = i <;> simp [hs, smul_eq_mul]
      have hsymbolic : (partialDeriv i (.primitive j word)).eval x =
          ∑ l : Fin (P j).argumentCount,
            if (P j).slot l = i then dG (Pi.single l (1 : ℝ)) else 0 := by
        change (terminalSum ((List.finRange (P j).argumentCount).map fun l =>
          if (P j).slot l = i then .primitive j (l :: word) else .constant 0)).eval x = _
        rw [eval_terminalSum]
        simp only [List.map_map, Function.comp_apply]
        rw [← Fin.sum_univ_def]
        apply Finset.sum_congr rfl
        intro l hl
        by_cases hs : (P j).slot l = i
        · simp [hs, TerminalExpression.eval, independentJet, hargEq x, K, dG]
        · simp [hs, TerminalExpression.eval]
      calc
        (partialDeriv i (.primitive j word)).eval x =
            ∑ l : Fin (P j).argumentCount,
              if (P j).slot l = i then dG (Pi.single l (1 : ℝ)) else 0 := hsymbolic
        _ = dG (arg (Pi.single i (1 : ℝ))) := hlinear.symm
        _ = fderiv ℝ (TerminalExpression.primitive j word).eval x (Pi.single i 1) := hchain.symm
  | affineExponential c a =>
      intro x hx
      let linear : Space D →L[ℝ] ℝ :=
        ∑ j : Fin D, a j • (ContinuousLinearMap.proj j)
      have hlinear (y : Space D) : linear y = ∑ j, a j * y j := by
        simp [linear, smul_eq_mul]
      have hlinearDir : linear (Pi.single i (1 : ℝ)) = a i := by
        simp [linear, smul_eq_mul, Pi.single_apply, eq_comm]
      have harg : HasFDerivAt (fun y : Space D => c + linear y) linear x :=
        linear.hasFDerivAt.const_add c
      have hdiff := harg.differentiableAt
      simp only [partialDeriv, TerminalExpression.eval]
      calc
        a i * Real.exp (c + ∑ j, a j * x j) =
            Real.exp (c + linear x) * linear (Pi.single i (1 : ℝ)) := by
              rw [hlinear x, hlinearDir]
              ring
        _ = fderiv ℝ (fun y : Space D => Real.exp (c + linear y)) x (Pi.single i 1) := by
              rw [fderiv_exp hdiff, harg.fderiv]
              simp [smul_eq_mul, hlinearDir]
        _ = fderiv ℝ (fun y : Space D => Real.exp (c + ∑ j, a j * y j)) x
              (Pi.single i 1) := by
              have heq :
                  (fun y : Space D => Real.exp (c + linear y)) =
                    (fun y : Space D => Real.exp (c + ∑ j, a j * y j)) := by
                funext y
                simp [hlinear]
              rw [heq]
  | rationalPower j q =>
      intro x hx
      let coord : Space D →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hcoord : HasFDerivAt (fun y : Space D => y j)
          coord x := by
        have hproj := coord.hasFDerivAt (x := x)
        apply hproj.congr_of_eventuallyEq
        filter_upwards [] with y
        simp [coord, ContinuousLinearMap.proj_apply]
      have hpow := hcoord.rpow_const (p := (q : ℝ)) (Or.inl (ne_of_gt hx))
      have hpowFderiv :
          fderiv ℝ (fun y : Space D => Real.rpow (y j) (q : ℝ)) x =
            ((q : ℝ) * Real.rpow (x j) ((q : ℝ) - 1)) • coord := by
        simpa only [Real.rpow_eq_pow] using hpow.fderiv
      have hcast : ((q - 1 : ℚ) : ℝ) = (q : ℝ) - 1 := by norm_num
      simp only [partialDeriv, TerminalExpression.eval]
      rw [hpowFderiv]
      by_cases hji : j = i
      · subst j
        simp [partialDeriv, TerminalExpression.eval, coord, ContinuousLinearMap.proj_apply,
          Pi.single_apply, hcast, smul_eq_mul]
      · simp [partialDeriv, TerminalExpression.eval, coord, ContinuousLinearMap.proj_apply,
          Pi.single_apply, hji, eq_comm]
  | add f g ihf ihg =>
      intro x hx
      rcases hx with ⟨hf, hg⟩
      have hdf := (analyticAt_eval f hf).differentiableAt
      have hdg := (analyticAt_eval g hg).differentiableAt
      simp only [partialDeriv, TerminalExpression.eval]
      change (partialDeriv i f).eval x + (partialDeriv i g).eval x =
        fderiv ℝ (f.eval + g.eval) x (Pi.single i 1)
      rw [fderiv_add hdf hdg, ihf x hf, ihg x hg]
      simp
  | mul f g ihf ihg =>
      intro x hx
      rcases hx with ⟨hf, hg⟩
      have hdf := (analyticAt_eval f hf).differentiableAt
      have hdg := (analyticAt_eval g hg).differentiableAt
      simp only [partialDeriv, TerminalExpression.eval]
      change (partialDeriv i f).eval x * g.eval x + f.eval x * (partialDeriv i g).eval x =
        fderiv ℝ (f.eval * g.eval) x (Pi.single i 1)
      rw [fderiv_mul hdf hdg, ihf x hf, ihg x hg]
      simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring_nf
  | inv f ih =>
      intro x hx
      rcases hx with ⟨hf, hne⟩
      have hdf := (analyticAt_eval f hf).differentiableAt
      have hInvDiff : DifferentiableAt ℝ Inv.inv (f.eval x) :=
        (hasFDerivAt_inv hne).differentiableAt
      simp only [partialDeriv, TerminalExpression.eval]
      change -1 * ((partialDeriv i f).eval x * ((f.eval x)⁻¹ * (f.eval x)⁻¹)) =
        fderiv ℝ (Inv.inv ∘ f.eval) x (Pi.single i 1)
      rw [fderiv_comp x hInvDiff hdf, fderiv_inv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ih x hf]
      simp [TerminalExpression.eval, smul_eq_mul]
      field_simp [hne]
      ring_nf
      simp
  | analytic a op args ih =>
      intro x hx
      rcases hx with ⟨hargsRegular, hball⟩
      let argsEval : Space D → Space a := fun y l => (args l).eval y
      have hargsAnalytic : AnalyticAt ℝ argsEval x :=
        AnalyticAt.pi fun l => analyticAt_eval (args l) (hargsRegular l)
      have hargsDiff : DifferentiableAt ℝ argsEval x := hargsAnalytic.differentiableAt
      have hargsDiffEach : ∀ l, DifferentiableAt ℝ (fun y => (args l).eval y) x :=
        fun l => (analyticAt_eval (args l) (hargsRegular l)).differentiableAt
      have hpi : fderiv ℝ argsEval x =
          ContinuousLinearMap.pi fun l => fderiv ℝ (args l).eval x := by
        simpa [argsEval] using fderiv_pi hargsDiffEach
      let v : Space a := fderiv ℝ argsEval x (Pi.single i (1 : ℝ))
      have hcoef (l : Fin a) :
          v l =
            fderiv ℝ (args l).eval x (Pi.single i (1 : ℝ)) := by
        change (fderiv ℝ argsEval x (Pi.single i (1 : ℝ))) l = _
        rw [hpi]
        simp [ContinuousLinearMap.pi_apply]
      have hlarge : argsEval x ∈ Metric.ball op.center (2 * op.radius) := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hball
        nlinarith [op.radius_positive]
      have hopen := op.analytic (argsEval x) hlarge
      have hopenDiff := hopen.differentiableAt
      let dOp : Space a →L[ℝ] ℝ := fderiv ℝ op.value (argsEval x)
      have hchain :
          fderiv ℝ (TerminalExpression.analytic a op args).eval x (Pi.single i 1) =
            ∑ l : Fin a, dOp (Pi.single l (1 : ℝ)) *
              fderiv ℝ (args l).eval x (Pi.single i (1 : ℝ)) := by
        have heval : (TerminalExpression.analytic a op args).eval = op.value ∘ argsEval := by
          funext y
          rfl
        rw [heval, fderiv_comp x hopenDiff hargsDiff]
        simp only [ContinuousLinearMap.comp_apply]
        have hvec : (∑ l : Fin a, v l • Pi.single l (1 : ℝ)) = v := pi_eq_sum_single v
        calc
          dOp (fderiv ℝ argsEval x (Pi.single i (1 : ℝ))) =
              dOp (∑ l : Fin a, v l • Pi.single l (1 : ℝ)) := by
                  change dOp v = dOp _
                  exact congrArg dOp hvec.symm
          _ = ∑ l : Fin a,
                v l • dOp (Pi.single l 1) := by
                  rw [map_sum]
                  simp only [map_smul]
          _ = ∑ l : Fin a,
                dOp (Pi.single l 1) * fderiv ℝ (args l).eval x (Pi.single i 1) := by
                  apply Finset.sum_congr rfl
                  intro l hl
                  rw [hcoef l]
                  simp [smul_eq_mul, mul_comm]
      have hsymbolic : (partialDeriv i (.analytic a op args)).eval x =
          ∑ l : Fin a, dOp (Pi.single l 1) *
            fderiv ℝ (args l).eval x (Pi.single i 1) := by
        change (terminalSum ((List.finRange a).map fun l =>
          .mul (.analytic a (BoundedAnalyticOperation.partialOp op l) args)
            (partialDeriv i (args l)))).eval x = _
        rw [eval_terminalSum]
        simp only [List.map_map, Function.comp_apply]
        rw [← Fin.sum_univ_def]
        apply Finset.sum_congr rfl
        intro l hl
        change fderiv ℝ op.value (argsEval x) (Pi.single l (1 : ℝ)) *
            (partialDeriv i (args l)).eval x =
          fderiv ℝ op.value (argsEval x) (Pi.single l (1 : ℝ)) *
            fderiv ℝ (args l).eval x (Pi.single i 1)
        rw [ih l x (hargsRegular l)]
      exact hsymbolic.trans hchain.symm

/-- The symbolic derivative evaluates to the actual partial derivative at regular points. -/
theorem eval_partialDeriv (e : TerminalExpression P) (i : Fin D) {x : Space D}
    (h : e.RegularAt x) :
    (partialDeriv i e).eval x = fderiv ℝ e.eval x (Pi.single i 1) := by
  exact eval_partialDeriv_aux e i x h

end TerminalExpression

end Hilbert16.MatchingSystems
