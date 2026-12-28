import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
/-! # Total real references of the selected ordinary interpolants -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Hilbert16.Blueprint
variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The selected strip contains the whole real axis, so real agreement holds
at every real argument. Source: 04-calculus.tex:715–745,751–786. -/
theorem interpolant_real_agreement_all {D : OrdinaryInterpolationDatum Q} {c c₀ C : ℝ}
    (I : LowerJetInterpolant Q D c c₀ C) (u : ℝ) :
    I.test.value u = fun j => (I.test.real_reference u j : ℂ) := by
  have hdom : (u : ℂ) ∈ I.test.domain := by
    rw [I.domain]
    simpa only [interpolationStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero]
      using Q.width_positive
  exact I.test.real_agreement u hdom

/-- The same total real reference is retained in every completion order.
Source: 04-calculus.tex:751–786. -/
theorem completeInterpolation_real_agreement {S : OrdinaryInterpolationScheme Q} {ι : Type}
    {inputs : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants inputs)
    (i : ι) (N : ℕ) (u : ℝ) :
    (U.completeTest i N).value u = fun j => ((U.completeTest i N).real_reference u j : ℂ) :=
  interpolant_real_agreement_all (U.selected i) u

/-- Every zero complex coordinate of the selected interpolant has a total
zero real reference. Source: 04-calculus.tex:715–745,751–786. -/
theorem completeInterpolation_reference_zero {S : OrdinaryInterpolationScheme Q} {ι : Type}
    {inputs : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants inputs)
    (i : ι) (N : ℕ) (j : Fin n)
    (hzero : ∀ z, (U.completeTest i N).value z j = 0) :
    ∀ u, (U.completeTest i N).real_reference u j = 0 := by
  intro u
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zero] using
    (congrFun (completeInterpolation_real_agreement U i N u) j).symm.trans (hzero u)

/-- Every affine constraint on the selected complex values also holds on the
whole real reference. Source: 04-calculus.tex:715–745,751–786. -/
theorem completeInterpolation_reference_constraints {S : OrdinaryInterpolationScheme Q} {ι : Type}
    {inputs : OrdinaryInterpolationFamilyInput S ι} (U : ControlledOrdinaryInterpolants inputs)
    (i : ι) (N : ℕ) (p : ℕ) (M : Fin p → Fin n → ℝ)
    (h : ∀ z, OrdinaryConstraint b M ((U.completeTest i N).value z)) :
    ∀ u, OrdinaryConstraint b M (fun j => ((U.completeTest i N).real_reference u j : ℂ)) := by
  intro u
  rw [← completeInterpolation_real_agreement U i N u]
  exact h u

end Hilbert16.InversePackets.DatumEstimates
