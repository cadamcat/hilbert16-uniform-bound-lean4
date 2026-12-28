import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.RootShellLower
/-! # Derivative identities for profile slices

The Fréchet derivative in a basis direction equals the one-variable
derivative along that line. Profile slices of a bounded analytic factor
are differentiable wherever their complex arguments stay in the domain.
Source: 09-subdivision.tex:233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The Fréchet derivative applied to a vector equals the one-variable
derivative along that vector. -/
theorem fderiv_apply_eq_deriv_line {n : ℕ} (F : Space n → ℝ) (X v : Space n)
    (hF : DifferentiableAt ℝ F X) :
    fderiv ℝ F X v = deriv (fun t : ℝ => F (X + t • v)) 0 := by
  have h1 : HasFDerivAt F (fderiv ℝ F X) X := hF.hasFDerivAt
  have hline : HasFDerivAt (fun t : ℝ => X + t • v)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] Space n)) 0 := by
    have hconst : HasFDerivAt (fun _ : ℝ => X) (0 : ℝ →L[ℝ] Space n) (0 : ℝ) :=
      hasFDerivAt_const X (0 : ℝ)
    have hsmul : HasFDerivAt (fun t : ℝ => t • v)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] Space n)) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v)
    have h := hconst.add hsmul
    simpa using h
  have h1' : HasFDerivAt F (fderiv ℝ F X) (X + (0 : ℝ) • v) := by
    have hpt : X + (0 : ℝ) • v = X := by
      funext i
      simp
    rwa [hpt]
  have hcomp := h1'.comp (0 : ℝ) hline
  have hderiv := hcomp.hasDerivAt.deriv
  have hsm : ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (1 : ℝ) = v := by
    simp [ContinuousLinearMap.smulRight_apply]
  have hcomp_apply : ((fderiv ℝ F X).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v))
      (1 : ℝ) = fderiv ℝ F X v := by
    rw [ContinuousLinearMap.comp_apply, hsm]
  rw [hcomp_apply] at hderiv
  exact hderiv.symm

/-- A profile slice of a bounded analytic factor is differentiable wherever
its complex arguments stay inside the field domain. -/
theorem factor_value_differentiable_profile {k n : ℕ}
    (F : BoundedAnalyticField (k + n + 1)) (β : Space k) (z : ℝ)
    {s : Set (Space n)} (hmem : ∀ Y ∈ s, complexify (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z)) ∈ F.domain) :
    DifferentiableOn ℝ (fun Y => F.realValue (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z))) s := by
  intro Y hY
  have hline : DifferentiableAt ℝ
      (fun Y : Space n => complexify (Fin.append (Fin.append β Y)
        (fun _ : Fin 1 => z))) Y := by
    refine differentiableAt_pi.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [complexify, Fin.append_left]
        exact differentiableAt_const _
      · simp only [complexify, Fin.append_left, Fin.append_right]
        have hproj : DifferentiableAt ℝ (fun x : Space n => x j) Y :=
          (ContinuousLinearMap.proj (R := ℝ) j : Space n →L[ℝ] ℝ).differentiableAt
        exact (Complex.ofRealCLM.differentiableAt).comp Y hproj
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [complexify, Fin.append_right]
      exact differentiableAt_const _
  have hanal : AnalyticAt ℂ F.value (complexify (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z))) :=
    F.analytic _ (hmem Y hY)
  have hval : DifferentiableAt ℂ F.value (complexify (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z))) :=
    hanal.differentiableAt
  have hre : DifferentiableAt ℝ (fun z : ℂ => z.re) (F.value (complexify
      (Fin.append (Fin.append β Y) (fun _ : Fin 1 => z)))) :=
    Complex.reCLM.differentiableAt
  have hcomp := hre.comp Y ((hval.restrictScalars ℝ).comp Y hline)
  have hfun : (fun Y => F.realValue (Fin.append (Fin.append β Y)
      (fun _ : Fin 1 => z))) =
      (fun z => z.re) ∘ F.value ∘
        (fun Y => complexify (Fin.append (Fin.append β Y) (fun _ : Fin 1 => z))) := by
    funext Y
    rfl
  rw [hfun]
  exact hcomp.differentiableWithinAt

end Hilbert16.TerminalModels
