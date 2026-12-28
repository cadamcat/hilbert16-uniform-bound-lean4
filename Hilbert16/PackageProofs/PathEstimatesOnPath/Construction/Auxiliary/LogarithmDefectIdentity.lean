import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
/-! # The antiholomorphic defect of the triangular logarithms -/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary

open Hilbert16.Blueprint

open Set Filter
open scoped Topology

/- Sketch. Write `∂̄₂ f z := fderiv ℝ f z 1 + I * fderiv ℝ f z I`. `D.domain ∩ P.domain` is
open and contains `z`. Free node: `D.logarithm (F.freeNode l) = fun w => P.freeLog w l` on
it (`free_identity`), so the two `fderiv`s agree (`Filter.EventuallyEq.fderiv_eq`); the
right side is ℂ-differentiable at `z` (`P.freeLog_analytic`, component `l`), and for a
ℂ-differentiable `g`, `fderiv ℝ g z v = deriv g z * v`, so `∂̄₂ = g' + I * (g' * I) = 0`.
Dependent node `i`: on `D.domain`, `D.logarithm i = fun w => Σ_l c_il * exp (D.logarithm l w)
+ D.background w i` (`dependency_identity`); every summand is real-differentiable at `z`
(`logarithm_smooth`, `background_smooth`, `D.domain_open`), `∂̄₂` is additive, and
`fderiv ℝ (exp ∘ g) z = exp (g z) • fderiv ℝ g z` (`HasFDerivAt.cexp`), so
`∂̄₂ (c * exp ∘ g) = c * exp (g z) * ∂̄₂ g`. -/
/-- The antiholomorphic defect `∂̄₂ f z = ∂_x f z + I ∂_y f z` of a function `f : ℂ → ℂ`
at a point `z`. -/
private def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I

private lemma dbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]

private lemma dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  have h : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    fderiv_add hf hg
  simp only [dbar, h, add_apply]
  ring

private lemma dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => c * f w) z = c * dbar f z := by
  have h : fderiv ℝ (fun w => c * f w) z = c • fderiv ℝ f z := fderiv_const_mul hf c
  simp only [dbar, h, smul_apply, smul_eq_mul]
  ring

private lemma dbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => Complex.exp (f w)) z = Complex.exp (f z) * dbar f z := by
  have h : fderiv ℝ (fun w => Complex.exp (f w)) z = Complex.exp (f z) • fderiv ℝ f z :=
    hf.hasFDerivAt.cexp.fderiv
  simp only [dbar, h, smul_apply, smul_eq_mul]
  ring

private lemma dbar_fun_sum {ι : Type*} (u : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ u, DifferentiableAt ℝ (f i) z) :
    dbar (fun w => ∑ i ∈ u, f i w) z = ∑ i ∈ u, dbar (f i) z := by
  simp only [dbar, fderiv_fun_sum hf, sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]

private lemma dbar_of_complex_differentiable {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  rw [dbar, hf.fderiv_restrictScalars ℝ]
  change fderiv ℂ f z 1 + Complex.I * fderiv ℂ f z Complex.I = 0
  have hI : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    have h := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
    simpa only [smul_eq_mul, mul_one] using h
  rw [hI, ← mul_assoc, Complex.I_mul_I]
  ring

/-- Free logarithms have no antiholomorphic defect, and a dependent logarithm carries the
defects of its later logarithms through the exact triangular identity plus the defect of its
background. Source: 02-flags.tex:33–49,352–364. -/
theorem BandDetermination.logarithm_defect_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (D : BandDetermination P) {z : ℂ} (hzD : z ∈ D.domain)
    (hzP : z ∈ P.domain) :
    (∀ l : Fin k, fderiv ℝ (D.logarithm (F.freeNode l)) z 1 +
        Complex.I * fderiv ℝ (D.logarithm (F.freeNode l)) z Complex.I = 0) ∧
    ∀ i, i ∉ Set.range F.freeNode →
      fderiv ℝ (D.logarithm i) z 1 + Complex.I * fderiv ℝ (D.logarithm i) z Complex.I =
        ∑ l, (F.coefficient i l : ℂ) * Complex.exp (D.logarithm l z) *
            (fderiv ℝ (D.logarithm l) z 1 + Complex.I * fderiv ℝ (D.logarithm l) z Complex.I) +
          (fderiv ℝ (fun w => D.background w i) z 1 +
            Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I) := by
  have hdom : D.domain ∈ 𝓝 z := D.domain_open.mem_nhds hzD
  have hdiff : ∀ j : Fin m, DifferentiableAt ℝ (D.logarithm j) z := fun j =>
    ((D.logarithm_smooth j).differentiableOn (by simp)).differentiableAt hdom
  constructor
  · intro l
    have hcongr : (fun w => D.logarithm (F.freeNode l) w) =ᶠ[𝓝 z]
        fun w => P.freeLog w l :=
      (show ∀ᶠ w in 𝓝 z, w ∈ D.domain from hdom).mono
        (fun w hw => D.free_identity w hw l)
    have hanalytic : AnalyticAt ℂ (fun w => P.freeLog w l) z := by
      have hproj : AnalyticAt ℂ (fun v : ComplexSpace k => v l) (P.freeLog z) :=
        ContinuousLinearMap.analyticAt
          (ContinuousLinearMap.proj (R := ℂ) l : ComplexSpace k →L[ℂ] ℂ) (P.freeLog z)
      exact hproj.comp (P.freeLog_analytic z hzP)
    show dbar (D.logarithm (F.freeNode l)) z = 0
    rw [dbar_congr hcongr]
    exact dbar_of_complex_differentiable hanalytic.differentiableAt
  · intro i hi
    have hbg : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => D.background w i) D.domain :=
      (ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).contDiff.comp_contDiffOn
        D.background_smooth
    have hdiffb : DifferentiableAt ℝ (fun w => D.background w i) z :=
      (hbg.differentiableOn (by simp)).differentiableAt hdom
    have hcongr : (fun w => D.logarithm i w) =ᶠ[𝓝 z]
        fun w => (∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) +
          D.background w i :=
      (show ∀ᶠ w in 𝓝 z, w ∈ D.domain from hdom).mono
        (fun w hw => D.dependency_identity w hw i hi)
    have hterm : ∀ j : Fin m,
        DifferentiableAt ℝ (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z :=
      fun j => (hdiff j).cexp.const_mul _
    have hsum : DifferentiableAt ℝ
        (fun w => ∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z :=
      DifferentiableAt.fun_sum (fun j _ => hterm j)
    show dbar (D.logarithm i) z =
      (∑ l, (F.coefficient i l : ℂ) * Complex.exp (D.logarithm l z) *
        dbar (D.logarithm l) z) + dbar (fun w => D.background w i) z
    calc dbar (D.logarithm i) z
        = dbar (fun w => (∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) +
            D.background w i) z := dbar_congr hcongr
      _ = dbar (fun w => ∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z +
            dbar (fun w => D.background w i) z := dbar_add hsum hdiffb
      _ = (∑ j, dbar (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z) +
            dbar (fun w => D.background w i) z := by
            rw [dbar_fun_sum Finset.univ _ (fun j _ => hterm j)]
      _ = (∑ j, (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j z) *
            dbar (D.logarithm j) z) + dbar (fun w => D.background w i) z := by
            congr 1
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have h1 : dbar (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z =
                (F.coefficient i j : ℂ) * dbar (fun w => Complex.exp (D.logarithm j w)) z :=
              dbar_const_mul _ ((hdiff j).cexp)
            have h2 : dbar (fun w => Complex.exp (D.logarithm j w)) z =
                Complex.exp (D.logarithm j z) * dbar (D.logarithm j) z :=
              dbar_cexp (hdiff j)
            rw [h1, h2]
            ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
