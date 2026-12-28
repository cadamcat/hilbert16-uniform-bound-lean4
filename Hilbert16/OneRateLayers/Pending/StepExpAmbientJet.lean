import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.Pending.AnalyticStepAnalytic
import Hilbert16.OneRateLayers.Pending.AnalyticStepDerivativePositive
import Hilbert16.OneRateLayers.Pending.SingletonJetNonzero
/-! # A logarithm derivative detects an ambient cutoff jet -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint
open ContinuousLinearMap

/-- A holomorphic differential with a nonzero real derivative has a nonzero
differential on the real part. If that real part vanished on every vector,
evaluation on `I` times each vector would force the imaginary part to vanish. -/
private lemma fderiv_re_ne_zero_of_complex {q : ℕ} {L : ComplexSpace q → ℂ}
    {x : ComplexSpace q} (hL : DifferentiableAt ℂ L x) (hderiv : fderiv ℝ L x ≠ 0) :
    fderiv ℝ (fun y => (L y).re) x ≠ 0 := by
  have hres : fderiv ℝ L x = (fderiv ℂ L x).restrictScalars ℝ :=
    hL.fderiv_restrictScalars ℝ
  have hcomp : fderiv ℝ (fun y => (L y).re) x = Complex.reCLM.comp (fderiv ℝ L x) := by
    have hfun : (fun y => (L y).re) = Complex.reCLM ∘ L := by
      ext y
      simp [Function.comp, Complex.reCLM_apply]
    rw [hfun, fderiv_comp x Complex.reCLM.differentiableAt (hL.restrictScalars ℝ)]
    simp [ContinuousLinearMap.fderiv]
  rw [hcomp]
  intro hzero
  apply hderiv
  rw [hres] at hzero ⊢
  ext v
  have hre (w : ComplexSpace q) : ((fderiv ℂ L x) w).re = 0 := by
    have happ := congr_arg (fun g : ComplexSpace q →L[ℝ] ℝ => g w) hzero
    simpa [comp_apply, coe_restrictScalars', Complex.reCLM_apply] using happ
  have him (w : ComplexSpace q) : ((fderiv ℂ L x) w).im = 0 := by
    have hI := hre (Complex.I • w)
    rw [(fderiv ℂ L x).map_smul Complex.I w, smul_eq_mul, Complex.I_mul_re] at hI
    simpa using hI
  rw [coe_restrictScalars']
  exact Complex.ext (hre v) (him v)

/-- Scaling a nonzero real linear map by a nonzero real keeps it nonzero. -/
private lemma smul_ne_zero_of_real_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {m : E →L[ℝ] ℝ} (hc : c ≠ 0) (hm : m ≠ 0) : c • m ≠ 0 := by
  intro h
  apply hm
  ext v
  have hv : c * m v = 0 := by
    have happ := congr_arg (fun g : E →L[ℝ] ℝ => g v) h
    simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using happ
  exact (mul_eq_zero.mp hv).resolve_left hc

/-- The real-to-complex cast is injective on continuous linear maps. -/
private lemma ofRealCLM_comp_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E →L[ℝ] ℝ} (hm : m ≠ 0) : Complex.ofRealCLM.comp m ≠ 0 := by
  intro h
  apply hm
  ext v
  apply Complex.ofReal_injective
  have happ := congr_arg (fun g : E →L[ℝ] ℂ => g v) h
  simpa [comp_apply, Complex.ofRealCLM_apply] using happ

/-- A nonzero differential of a holomorphic ambient logarithm forces a
nonzero ambient first jet of its step cutoff at the same input.
Source: `04-calculus.tex:95–109`; `07-regular.tex:511–526`.
Complex linearity makes the real differential of its real part nonzero: if the
real part vanished, apply it also to `I` times each vector. The cutoff has
differential equal to that real functional times the positive scalar
`deriv analyticStep (a * exp (L x).re - offset) * a * exp (L x).re`.
Use the singleton-jet detection lemma after casting this real output to complex. -/
theorem stepExp_singleton_jet_of_fderiv_ne_zero
    {q : ℕ} (L : ComplexSpace q → ℂ) (x : ComplexSpace q)
    (a offset : ℝ) (ha : 0 < a)
    (hL : DifferentiableAt ℂ L x)
    (hderiv : fderiv ℝ L x ≠ 0) :
    ∃ slot : ComplexDerivativeSlot q,
      complexIndependentJet [slot]
        (fun y : ComplexSpace q =>
          (analyticStep (a * Real.exp (L y).re - offset) : ℂ)) x ≠ 0 := by
  refine exists_singleton_jet_ne_zero_of_fderiv_ne_zero _ x ?_
  have hρ : fderiv ℝ (fun y => (L y).re) x ≠ 0 := fderiv_re_ne_zero_of_complex hL hderiv
  have hρ_fun : (fun y => (L y).re) = Complex.reCLM ∘ L := by
    ext y
    simp [Function.comp, Complex.reCLM_apply]
  have hρ_fderiv : fderiv ℝ (fun y => (L y).re) x = Complex.reCLM.comp (fderiv ℝ L x) := by
    rw [hρ_fun, fderiv_comp x Complex.reCLM.differentiableAt (hL.restrictScalars ℝ)]
    simp [ContinuousLinearMap.fderiv]
  have hρAt : HasFDerivAt (fun y => (L y).re) (fderiv ℝ (fun y => (L y).re) x) x := by
    rw [hρ_fderiv, hρ_fun]
    exact Complex.reCLM.hasFDerivAt.comp x (hL.restrictScalars ℝ).hasFDerivAt
  have hexp_fun : (fun y => Real.exp (L y).re) = Real.exp ∘ fun y => (L y).re := by
    ext y
    rfl
  have hexpAt : HasFDerivAt (fun y => Real.exp (L y).re)
      (Real.exp (L x).re • fderiv ℝ (fun y => (L y).re) x) x := by
    rw [hexp_fun]
    exact (Real.hasDerivAt_exp (L x).re).comp_hasFDerivAt (f := fun y => (L y).re) x hρAt
  have hmulAt : HasFDerivAt (fun y => a * Real.exp (L y).re)
      (a • (Real.exp (L x).re • fderiv ℝ (fun y => (L y).re) x)) x :=
    hexpAt.const_mul a
  have hφAt : HasFDerivAt (fun y => a * Real.exp (L y).re - offset)
      (a • (Real.exp (L x).re • fderiv ℝ (fun y => (L y).re) x)) x :=
    hmulAt.sub_const offset
  have hstepDiff : DifferentiableAt ℝ analyticStep (a * Real.exp (L x).re - offset) :=
    (analyticOnNhd_analyticStep _ (Set.mem_univ _)).differentiableAt
  have hstepAt : HasDerivAt analyticStep
      (deriv analyticStep (a * Real.exp (L x).re - offset))
      (a * Real.exp (L x).re - offset) :=
    hstepDiff.hasDerivAt
  have hcut_fun : (fun y => analyticStep (a * Real.exp (L y).re - offset)) =
      analyticStep ∘ fun y => a * Real.exp (L y).re - offset := by
    ext y
    rfl
  have hcutAt : HasFDerivAt (fun y => analyticStep (a * Real.exp (L y).re - offset))
      (deriv analyticStep (a * Real.exp (L x).re - offset) •
        (a • (Real.exp (L x).re • fderiv ℝ (fun y => (L y).re) x))) x := by
    rw [hcut_fun]
    exact HasDerivAt.comp_hasFDerivAt (h₂ := analyticStep)
      (f := fun y => a * Real.exp (L y).re - offset) x hstepAt hφAt
  have hscale : deriv analyticStep (a * Real.exp (L x).re - offset) * a *
      Real.exp (L x).re ≠ 0 := by
    have hstep_pos : 0 < deriv analyticStep (a * Real.exp (L x).re - offset) :=
      analyticStep_deriv_positive _
    have hexp_pos : 0 < Real.exp (L x).re := Real.exp_pos _
    have hpos : 0 < deriv analyticStep (a * Real.exp (L x).re - offset) * a *
        Real.exp (L x).re := by
      positivity
    exact hpos.ne'
  have hreal : (deriv analyticStep (a * Real.exp (L x).re - offset) * a *
      Real.exp (L x).re) • fderiv ℝ (fun y => (L y).re) x ≠ 0 :=
    smul_ne_zero_of_real_clm hscale hρ
  have hreal' : deriv analyticStep (a * Real.exp (L x).re - offset) •
      (a • (Real.exp (L x).re • fderiv ℝ (fun y => (L y).re) x)) ≠ 0 := by
    rw [← mul_smul, ← mul_smul]
    simpa [mul_assoc] using hreal
  have hcut : fderiv ℝ (fun y => analyticStep (a * Real.exp (L y).re - offset)) x =
      deriv analyticStep (a * Real.exp (L x).re - offset) •
        (a • (Real.exp (L x).re • fderiv ℝ (fun y => (L y).re) x)) :=
    hcutAt.fderiv
  have hcast : (fun y => (analyticStep (a * Real.exp (L y).re - offset) : ℂ)) =
      Complex.ofRealCLM ∘ fun y => analyticStep (a * Real.exp (L y).re - offset) := by
    ext y
    simp [Function.comp, Complex.ofRealCLM_apply]
  have hrealDiff : DifferentiableAt ℝ
      (fun y => analyticStep (a * Real.exp (L y).re - offset)) x :=
    hcutAt.differentiableAt
  rw [hcast, fderiv_comp x Complex.ofRealCLM.differentiableAt hrealDiff,
    ContinuousLinearMap.fderiv, hcut]
  exact ofRealCLM_comp_ne_zero hreal'

end Hilbert16.OneRateLayers
