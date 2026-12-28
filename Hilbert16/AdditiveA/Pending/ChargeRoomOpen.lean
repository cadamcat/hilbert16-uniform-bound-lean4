import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Openness of the bounded charge room of the damped model
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The complex box of bounded arguments is open: it is cut out by four strict norm
inequalities between continuous functions. -/
private lemma isOpen_additiveABoundedBox (S : AdditiveASpec) (r ρ : ℝ) :
    IsOpen (additiveABoundedBox S r ρ) := by
  have h1 : IsOpen {y : AdditiveABoundedPoint S | ‖y.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have h4 : IsOpen {y : AdditiveABoundedPoint S |
      ‖y.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt
      (continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const))
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- The imaginary-part bound on the logarithmic correction slot is open. -/
private lemma isOpen_additiveABoundedImag (S : AdditiveASpec) (κ : ℝ) :
    IsOpen {y : AdditiveABoundedPoint S | |y.1.im| < κ} :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const

/-- The bounded charge room of a damped certificate is open.

It is the preimage under the continuous linear map `additiveAComplexBoundedCLM C` of the
open intersection of the bounded box with the open imaginary-part bound on the
logarithmic correction slot. -/
theorem isOpen_additiveAChargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (κ r ρ : ℝ) : IsOpen (additiveAChargeRoom C κ r ρ) := by
  have h : additiveAChargeRoom C κ r ρ =
      additiveAComplexBoundedCLM C ⁻¹'
        (additiveABoundedBox S r ρ ∩
          {y : AdditiveABoundedPoint S | |y.1.im| < κ}) := rfl
  rw [h]
  exact ((isOpen_additiveABoundedBox S r ρ).inter
    (isOpen_additiveABoundedImag S κ)).preimage (additiveAComplexBoundedCLM C).continuous

end Hilbert16.AdditiveA
