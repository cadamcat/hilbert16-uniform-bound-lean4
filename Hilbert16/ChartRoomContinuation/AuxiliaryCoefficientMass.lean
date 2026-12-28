import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInitialFormula
import Hilbert16.ImplicitRoots.InterpolationFunctions
/-! # Finite coefficient bound for the auxiliary correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

private theorem interpolationSize_add_single_le
    {n : ℕ} {b : Space n} (Q : OrdinaryInterpolationRequest n b)
    (coeff : ℕ → Space n) (d : ℕ) (v : Space n) :
    iSize Q (coeff + Pi.single d v) 0 0 ≤ iSize Q coeff 0 0 + ‖v‖ := by
  let single : ℕ → Space n := Pi.single d v
  have singleNorm (a : ℕ) : ‖single a‖ = if a = d then ‖v‖ else 0 := by
    by_cases h : a = d
    · subst a
      simp [single]
    · simp [single, h]
  have mass : (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖single a‖) ≤ ‖v‖ := by
    simp_rw [singleNorm]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  simp only [iSize, norm_zero, add_zero]
  change (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff a + single a‖) ≤ _
  calc
    _ ≤ ∑ a ∈ Finset.range (Q.matchOrder + 1), (‖coeff a‖ + ‖single a‖) :=
      Finset.sum_le_sum fun a _ => norm_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl mass

/-- The auxiliary correction increases the total coefficient norm by at most
its two vector norms multiplied by `1 + tan(c*h)^2`.
Source: `04-calculus.tex:714–744,765–780`. -/
theorem auxiliaryInterpolation_size_le
    {n : ℕ} {b : Space n} (Q : OrdinaryInterpolationRequest n b)
    (c h : ℝ) (coeff : ℕ → Space n) (ev od : Space n) :
    iSize Q (auxiliaryInterpolationCoefficients c h Q.lowerOrder coeff ev od) 0 0 ≤
      iSize Q coeff 0 0 + (1 + Real.tan (c * h) ^ 2) * (‖ev‖ + ‖od‖) := by
  let s := Real.tan (c * h) ^ 2
  let e := interpolationEven Q.lowerOrder
  let o := interpolationOdd Q.lowerOrder
  let f₁ : ℕ → Space n := coeff + Pi.single e (s • ev)
  let f₂ : ℕ → Space n := f₁ + Pi.single (e + 2) ev
  let f₃ : ℕ → Space n := f₂ + Pi.single o (s • od)
  calc
    _ ≤ iSize Q f₃ 0 0 + ‖od‖ := interpolationSize_add_single_le Q f₃ (o + 2) od
    _ ≤ iSize Q f₂ 0 0 + ‖s • od‖ + ‖od‖ :=
      add_le_add (interpolationSize_add_single_le Q f₂ o (s • od)) le_rfl
    _ ≤ iSize Q f₁ 0 0 + ‖ev‖ + ‖s • od‖ + ‖od‖ :=
      add_le_add (add_le_add (interpolationSize_add_single_le Q f₁ (e + 2) ev) le_rfl) le_rfl
    _ ≤ iSize Q coeff 0 0 + ‖s • ev‖ + ‖ev‖ + ‖s • od‖ + ‖od‖ :=
      add_le_add (add_le_add (add_le_add (interpolationSize_add_single_le Q coeff e (s • ev))
        le_rfl) le_rfl) le_rfl
    _ = _ := by
      have nonnegative : 0 ≤ s := sq_nonneg _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg nonnegative]
      dsimp [s]
      ring

#print axioms auxiliaryInterpolation_size_le

end Hilbert16.FramePolynomial.ChartRoomAssembly
