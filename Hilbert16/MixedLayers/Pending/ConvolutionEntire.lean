import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# The ordered exponential convolution is entire

The convolution of a nonempty list of exponential kernels is an entire
function of all its costs and of the clock, including at repeated costs.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem exponentialConvolution_ofFn_one (f : Fin 1 → ℂ) (L : ℂ) :
    exponentialConvolution (List.ofFn f) L = Complex.exp (-f 0 * L) := by
  have h : List.ofFn f = [f 0] := by
    simp [List.ofFn_succ]
  rw [h]
  rfl

private theorem exponentialConvolution_cons_cons (a b : ℂ) (tail : List ℂ) (L : ℂ) :
    exponentialConvolution (a :: b :: tail) L =
      L * ∫ t in (0 : ℝ)..1,
        Complex.exp (-a * (L * (t : ℂ))) *
          exponentialConvolution (b :: tail) (L * (1 - (t : ℂ))) := rfl

private theorem exponentialConvolution_ofFn_succ {r : ℕ} (f : Fin (r + 2) → ℂ) (L : ℂ) :
    exponentialConvolution (List.ofFn f) L =
      L * ∫ t in (0 : ℝ)..1,
        Complex.exp (-f 0 * (L * (t : ℂ))) *
          exponentialConvolution (List.ofFn (fun i : Fin (r + 1) => f i.succ)) (L * (1 - (t : ℂ))) := by
  have h1 : List.ofFn f = f 0 :: f (Fin.succ 0) :: List.ofFn (fun i : Fin r => f i.succ.succ) := by
    rw [List.ofFn_succ (f := f)]
    rw [List.ofFn_succ (f := fun i => f i.succ)]
  have h2 : (f (Fin.succ 0) :: List.ofFn (fun i : Fin r => f i.succ.succ)) =
      List.ofFn (fun i : Fin (r + 1) => f i.succ) := by
    rw [List.ofFn_succ (f := fun i => f i.succ)]
  rw [h1]
  rw [exponentialConvolution_cons_cons]
  rw [h2]

private theorem exponentialConvolution_entire_zero :
    AnalyticOnNhd ℂ
      (fun x : (Fin 1 → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ := by
  intro x _
  have heq : (fun y : (Fin 1 → ℂ) × ℂ => exponentialConvolution (List.ofFn y.1) y.2) =
      fun y => Complex.exp (-(y.1 0) * y.2) := by
    ext y
    exact exponentialConvolution_ofFn_one y.1 y.2
  rw [heq]
  have h1 : AnalyticAt ℂ (fun y : (Fin 1 → ℂ) × ℂ => y.1 0) x :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).analyticAt x
  have h2 : AnalyticAt ℂ (fun y : (Fin 1 → ℂ) × ℂ => y.2) x :=
    (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).analyticAt x
  have hneg : AnalyticAt ℂ (fun y : (Fin 1 → ℂ) × ℂ => -(y.1 0)) x := h1.neg
  have hmul : AnalyticAt ℂ (fun y : (Fin 1 → ℂ) × ℂ => -(y.1 0) * y.2) x := hneg.mul h2
  exact hmul.cexp'

private def toCoord (n : ℕ) (i : Fin (n + 1)) : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ :=
  if h : i.val < n then
    (ContinuousLinearMap.proj (⟨i.val, h⟩ : Fin n)).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)
  else
    ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ

private def toCS (n : ℕ) : ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  ContinuousLinearMap.pi (toCoord n)

private def fromCS (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ) :=
  (ContinuousLinearMap.pi fun j : Fin n => ContinuousLinearMap.proj j.castSucc).prod
    (ContinuousLinearMap.proj (Fin.last n))

private theorem fromCS_toCS (n : ℕ) (x : (Fin n → ℂ) × ℂ) :
    fromCS n (toCS n x) = x := by
  ext j
  · simp only [fromCS, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi',
      toCS, toCoord, Fin.val_castSucc, Fin.is_lt, dite_eq_left, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', Function.comp_apply]
  · simp only [fromCS, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      toCS, ContinuousLinearMap.coe_pi', toCoord, Fin.val_last, lt_self_iff_false, dite_eq_right,
      not_false_eq_true, ContinuousLinearMap.coe_snd']

private def stepArgCLM (r : ℕ) (t : ℂ) :
    ComplexSpace (r + 3) →L[ℂ] ((Fin (r + 1) → ℂ) × ℂ) :=
  (ContinuousLinearMap.pi fun i : Fin (r + 1) =>
    (ContinuousLinearMap.proj i.succ).comp
      ((ContinuousLinearMap.fst ℂ (Fin (r + 2) → ℂ) ℂ).comp (fromCS (r + 2)))).prod
    ((1 - t) • ((ContinuousLinearMap.snd ℂ (Fin (r + 2) → ℂ) ℂ).comp (fromCS (r + 2))))

private def stepIntegrand (r : ℕ) (t : ℝ) (z : ComplexSpace (r + 3)) : ℂ :=
  let x := fromCS (r + 2) z
  Complex.exp (-(x.1 0) * (x.2 * (t : ℂ))) *
    exponentialConvolution (List.ofFn (fun i : Fin (r + 1) => x.1 i.succ)) (x.2 * (1 - (t : ℂ)))

private theorem stepIntegrand_analytic (r : ℕ)
    (ih : AnalyticOnNhd ℂ (fun x : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ)
    (t : ℝ) :
    AnalyticOnNhd ℂ (stepIntegrand r t) univ := by
  intro z _
  set c0 : ComplexSpace (r + 3) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin (r + 2))).comp
      ((ContinuousLinearMap.fst ℂ (Fin (r + 2) → ℂ) ℂ).comp (fromCS (r + 2)))
  set c2 : ComplexSpace (r + 3) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (Fin (r + 2) → ℂ) ℂ).comp (fromCS (r + 2))
  have h_c0 : AnalyticAt ℂ (fun w => (fromCS (r + 2) w).1 0) z := c0.analyticAt z
  have h_c2 : AnalyticAt ℂ (fun w => (fromCS (r + 2) w).2) z := c2.analyticAt z
  have h_exp_arg : AnalyticAt ℂ (fun w => -((fromCS (r + 2) w).1 0) * ((fromCS (r + 2) w).2 * (t : ℂ))) z := by
    have hneg : AnalyticAt ℂ (fun w => -((fromCS (r + 2) w).1 0)) z := h_c0.neg
    have hlin : AnalyticAt ℂ (fun w => (fromCS (r + 2) w).2 * (t : ℂ)) z :=
      h_c2.mul analyticAt_const
    exact hneg.mul hlin
  have h_fac1 : AnalyticAt ℂ (fun w => Complex.exp (-((fromCS (r + 2) w).1 0) * ((fromCS (r + 2) w).2 * (t : ℂ)))) z :=
    h_exp_arg.cexp'
  have h_fac2 : AnalyticAt ℂ (fun w =>
      exponentialConvolution (List.ofFn (fun i : Fin (r + 1) => (fromCS (r + 2) w).1 i.succ))
        ((fromCS (r + 2) w).2 * (1 - (t : ℂ)))) z := by
    have h_comp := (ih (stepArgCLM r (t : ℂ) z) trivial).compContinuousLinearMap
    have heq : (fun w => exponentialConvolution (List.ofFn (fun i : Fin (r + 1) => (fromCS (r + 2) w).1 i.succ))
        ((fromCS (r + 2) w).2 * (1 - (t : ℂ)))) =
        (fun y : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn y.1) y.2) ∘ (stepArgCLM r (t : ℂ)) := by
      ext w
      dsimp [stepArgCLM]
      congr 1
      rw [mul_comm]
      rfl
    rw [heq]
    exact h_comp
  exact h_fac1.mul h_fac2

private theorem stepIntegrand_continuous (r : ℕ)
    (ih : AnalyticOnNhd ℂ (fun x : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ) :
    Continuous (fun p : ℝ × ComplexSpace (r + 3) => stepIntegrand r p.1 p.2) := by
  have hfrom : Continuous (fun p : ℝ × ComplexSpace (r + 3) => fromCS (r + 2) p.2) :=
    (fromCS (r + 2)).continuous.comp continuous_snd
  have hc0 : Continuous (fun p : ℝ × ComplexSpace (r + 3) => (fromCS (r + 2) p.2).1 0) :=
    ((continuous_apply 0).comp continuous_fst).comp hfrom
  have hc2 : Continuous (fun p : ℝ × ComplexSpace (r + 3) => (fromCS (r + 2) p.2).2) :=
    continuous_snd.comp hfrom
  have hct : Continuous (fun p : ℝ × ComplexSpace (r + 3) => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hfac1 : Continuous (fun p : ℝ × ComplexSpace (r + 3) =>
      Complex.exp (-((fromCS (r + 2) p.2).1 0) * ((fromCS (r + 2) p.2).2 * (p.1 : ℂ)))) :=
    Complex.continuous_exp.comp (hc0.neg.mul (hc2.mul hct))
  have harg : Continuous (fun p : ℝ × ComplexSpace (r + 3) =>
      ((fun i : Fin (r + 1) => (fromCS (r + 2) p.2).1 i.succ), (fromCS (r + 2) p.2).2 * (1 - (p.1 : ℂ)))) := by
    refine Continuous.prodMk ?_ (hc2.mul (continuous_const.sub hct))
    apply continuous_pi
    intro i
    exact ((continuous_apply i.succ).comp continuous_fst).comp hfrom
  have hfac2 : Continuous (fun p : ℝ × ComplexSpace (r + 3) =>
      exponentialConvolution (List.ofFn (fun i : Fin (r + 1) => (fromCS (r + 2) p.2).1 i.succ))
        ((fromCS (r + 2) p.2).2 * (1 - (p.1 : ℂ)))) :=
    ih.continuous.comp harg
  exact hfac1.mul hfac2

private theorem exponentialConvolution_entire_succ (r : ℕ)
    (ih : AnalyticOnNhd ℂ (fun x : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ) :
    AnalyticOnNhd ℂ (fun x : (Fin (r + 2) → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ := by
  have hParam : AdditivePrimitives.ParamAnalytic (univ : Set (ComplexSpace (r + 3))) (stepIntegrand r) 0 1 := {
    analytic := fun s _ => stepIntegrand_analytic r ih s
    continuous := (stepIntegrand_continuous r ih).continuousOn
  }
  have h_int_cs : AnalyticOnNhd ℂ (fun z : ComplexSpace (r + 3) => ∫ t in (0 : ℝ)..1, stepIntegrand r t z) univ :=
    AdditivePrimitives.ParamAnalytic.analyticOnNhd_integral hParam isOpen_univ zero_le_one
  intro x _
  have h_snd : AnalyticAt ℂ (fun y : (Fin (r + 2) → ℂ) × ℂ => y.2) x :=
    (ContinuousLinearMap.snd ℂ (Fin (r + 2) → ℂ) ℂ).analyticAt x
  have h_int_at : AnalyticAt ℂ (fun y : (Fin (r + 2) → ℂ) × ℂ =>
      ∫ t in (0 : ℝ)..1, stepIntegrand r t (toCS (r + 2) y)) x :=
    (h_int_cs (toCS (r + 2) x) trivial).compContinuousLinearMap
  have h_mul := h_snd.mul h_int_at
  change AnalyticAt ℂ (fun y : (Fin (r + 2) → ℂ) × ℂ =>
    y.2 * ∫ t in (0 : ℝ)..1, stepIntegrand r t (toCS (r + 2) y)) x at h_mul
  have heq : (fun y : (Fin (r + 2) → ℂ) × ℂ => y.2 * ∫ t in (0 : ℝ)..1, stepIntegrand r t (toCS (r + 2) y)) =
      fun y : (Fin (r + 2) → ℂ) × ℂ => exponentialConvolution (List.ofFn y.1) y.2 := by
    ext y
    rw [exponentialConvolution_ofFn_succ y.1 y.2]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [stepIntegrand]
    rw [fromCS_toCS]
  rw [heq] at h_mul
  exact h_mul

/- Proof sketch. Induction on `r`. For `r = 0` the function is
`exp (-(x.1 0) * x.2)`, entire. For `r + 1`, by the definition the value is
`x.2 * ∫ t in 0..1, exp (-(x.1 0) * (x.2 * t)) * conv (tail) (x.2 * (1 - t))`;
transport `(Fin (r + 2) → ℂ) × ℂ` to `ComplexSpace (r + 3)` by a continuous
linear equivalence, and apply `ParamAnalytic.analyticOnNhd_integral` on `univ`
(the integrand is jointly continuous and, for each `t`, entire by the induction
hypothesis composed with an affine map). -/
/-- The ordered exponential convolution is entire jointly in its costs and its
clock. Source: `08-mixed.tex:326–356`. -/
theorem exponentialConvolution_entire (r : ℕ) :
    AnalyticOnNhd ℂ
      (fun x : (Fin (r + 1) → ℂ) × ℂ => exponentialConvolution (List.ofFn x.1) x.2) univ := by
  induction r with
  | zero => exact exponentialConvolution_entire_zero
  | succ r ih => exact exponentialConvolution_entire_succ r ih

end Hilbert16.MixedLayers
