import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.PreparedVerticalTaylor
/-! # Angular components of a holomorphic determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

private theorem holomorphic_directional_component {g : ℂ → ℂ} {z : ℂ}
    (analytic : AnalyticAt ℂ g z) (read : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (fun w => read (g w)) z Complex.I = read (Complex.I * deriv g z) := by
  have realDerivative := analytic.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have scalarDerivative := read.hasFDerivAt.comp z realDerivative
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) scalarDerivative.fderiv

/-- A second derivative bound on the actual segment supplies the real
part, signed imaginary part, and both components of the vertical
derivative. Source: `02-flags.tex:389–404,532–552`. -/
theorem holomorphic_verticalTaylor_components {g : ℂ → ℂ} {U : Set ℂ} (openU : IsOpen U)
    (analytic : AnalyticOnNhd ℂ g U) {u v M f L : ℝ}
    (segment : ∀ t ∈ uIcc 0 v, (u : ℂ) + Complex.I * t ∈ U)
    (curvature : ∀ t ∈ uIcc 0 v, ‖iteratedDeriv 2 g ((u : ℂ) + Complex.I * t)‖ ≤ M)
    (realValue : g (u : ℂ) = (f : ℂ)) (realSpeed : deriv g (u : ℂ) = (L : ℂ)) :
    let z := (u : ℂ) + Complex.I * (v : ℂ)
    |(g z).re - f| ≤ M * |v| ^ 2 ∧ |(g z).im - v * L| ≤ M * |v| ^ 2 ∧
    |fderiv ℝ (fun w => (g w).im) z Complex.I - L| ≤ M * |v| ∧
      |fderiv ℝ (fun w => (g w).re) z Complex.I| ≤ M * |v| := by
  intro z
  obtain ⟨value, speed⟩ := holomorphic_verticalTaylor_norm openU analytic segment curvature
  rw [realValue, realSpeed] at value
  rw [realSpeed] at speed
  have present : z ∈ U := segment v right_mem_uIcc
  have phaseDerivative : fderiv ℝ (fun w => (g w).im) z Complex.I = (deriv g z).re := by
    simpa [Complex.mul_im] using holomorphic_directional_component (analytic z present) Complex.imCLM
  have realDerivative : fderiv ℝ (fun w => (g w).re) z Complex.I = -(deriv g z).im := by
    simpa [Complex.mul_re] using holomorphic_directional_component (analytic z present) Complex.reCLM
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im] using
      (Complex.abs_re_le_norm _).trans value
  · simpa [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im] using
      (Complex.abs_im_le_norm _).trans value
  · rw [phaseDerivative]
    simpa only [Complex.sub_re, Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans speed
  · rw [realDerivative, abs_neg]
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using (Complex.abs_im_le_norm _).trans speed

/-- The first complex derivative of the actual logarithm reads the speed
of its own real reference at the same old column. Source:
`02-flags.tex:352–365,389–404`. -/
theorem BandDetermination.deriv_eq_rate {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P)
    (retained : D.domain ⊆ P.domain)
    (background : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    {u : ℝ} (started : P.start < u) (hit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ))
    (i : Fin m) :
    deriv (D.logarithm i) (u : ℂ) = (P.rate i u : ℂ) := by
  have jet := BandDetermination.referenceJet_eq_iteratedDeriv D retained background started hit realBackground i 1
  have realDeriv : HasDerivAt (P.referenceLog i) (P.rate i u) u :=
    ((P.referenceLog_smooth i).differentiable (by simp) u).hasDerivAt
  have castDeriv : HasDerivAt (fun t => (P.referenceLog i t : ℂ)) (P.rate i u : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u realDeriv
  rw [show ∀ f : ℝ → ℂ, realJet 1 f = deriv f by intro f; rfl,
    iteratedDeriv_one, castDeriv.deriv] at jet
  exact jet.symm

#print axioms holomorphic_verticalTaylor_components
#print axioms BandDetermination.deriv_eq_rate

end Hilbert16.CleanRoom
