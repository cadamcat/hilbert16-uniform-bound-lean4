import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.Blueprint.Controls
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/- Proof sketch. As `contDiff_realTaylor_extension` (Pending/TaylorExtension.lean:19), with
smoothness in place of analyticity. `realTaylor N ρ z.re z.im` is
`∑ h ∈ Finset.range (N + 1), (Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ρ z.re`
(the `change` there), and `realJet h ρ` is `deriv^[h] ρ`. Each `deriv^[h] ρ` is
`ContDiff ℝ (⊤ : ℕ∞)` (`ContDiff.iterate_deriv h hρ`); compose with `Complex.reCLM.contDiff`.
The map `z ↦ Complex.I * (z.im : ℂ)` is smooth
(`contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)`); conclude with
`ContDiff.sum`, `.pow`, `.div_const` and `.mul`. -/
/-- The finite Taylor extension in the imaginary direction of a smooth real-parameter reference
is smooth on the plane. -/
theorem contDiff_realTaylor_extension_smooth (N : ℕ) {ρ : ℝ → ℂ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => realTaylor N ρ z.re z.im) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℂ => Complex.I * (z.im : ℂ)) := by
    exact contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)
  have hcoeff (h : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℂ => realJet h ρ z.re) := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℂ => deriv^[h] ρ (Complex.reCLM z))
    exact (ContDiff.iterate_deriv h hρ).comp Complex.reCLM.contDiff
  have hterm (h : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℂ =>
        (Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ρ z.re) := by
    exact ((hbase.pow h).div_const (c := (h.factorial : ℂ))).mul (hcoeff h)
  have hsum : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℂ => ∑ h ∈ Finset.range (N + 1),
        (Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ρ z.re) := by
    apply ContDiff.sum
    intro h hh
    exact hterm h
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => ∑ h ∈ Finset.range (N + 1),
    (Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ρ z.re)
  exact hsum

end Hilbert16.OneRateLayers.PathSupply
