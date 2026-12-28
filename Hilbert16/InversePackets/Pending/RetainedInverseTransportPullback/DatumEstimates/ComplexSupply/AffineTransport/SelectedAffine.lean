import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Formula
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedCoefficients
/-! # Affine equations of the same arbitrary selected interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- Every selected initial formula retains the input affine equations. Its
unused coefficient at zero requires no normalization of the selected test.
Source: 04-calculus.tex:715–727. -/
theorem interpolation_selected_initial_affine (D : OrdinaryInterpolationDatum Q)
    (w : Space n) {c c₀ C : ℝ} (hc : 0 < c) (I : LowerJetInterpolant Q D c c₀ C)
    (hzero : interpolationRealForm w (D.jet 0) = interpolationRealForm w b)
    (hjet : ∀ a, 0 < a → a ≤ Q.matchOrder → interpolationRealForm w (D.jet a) = 0)
    (z : ℂ) :
    interpolationComplexForm w (interpolationInitial D c c₀ I.coefficient z) =
      (interpolationRealForm w b : ℂ) := by
  let coeff := fun a => if a = 0 then (0 : Space n) else I.coefficient a
  have hδ : interpolationRealForm w (D.jet 0 - b) = 0 := by
    rw [map_sub, hzero, sub_self]
  have hcanonical := interpolation_jetCoeff_kernel (interpolationRealForm w)
    c c₀ D.jet (D.jet 0 - b) Q.matchOrder hδ hjet
  have hcoeff : ∀ a, a ≤ Q.matchOrder → interpolationRealForm w (coeff a) = 0 := by
    intro a ha
    by_cases hz : a = 0
    · simp [coeff, hz]
    · simp only [coeff, if_neg hz]
      rw [interpolation_selected_positive_coefficients D hc I a (Nat.pos_of_ne_zero hz) ha]
      exact hcanonical a ha
  have hformula : interpolationInitial D c c₀ I.coefficient z =
      interpolationInitial D c c₀ coeff z := by
    ext j
    dsimp only [interpolationInitial]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases hz : a = 0 <;> simp [coeff, hz]
  rw [hformula]
  exact interpolation_initial_affine D w c c₀ coeff hδ hcoeff z

/-- The same arbitrary selected interpolant preserves every affine equation
of its input jets and target. Its real and imaginary target equations force
both correction vectors into the same homogeneous kernel.
Source: 04-calculus.tex:715–745. -/
theorem interpolation_selected_affine (D : OrdinaryInterpolationDatum Q)
    (w : Space n) {c c₀ C : ℝ} (hc : 0 < c) (I : LowerJetInterpolant Q D c c₀ C)
    (hheight : |c * D.height| < Real.pi / 2)
    (hzero : interpolationRealForm w (D.jet 0) = interpolationRealForm w b)
    (hjet : ∀ a, 0 < a → a ≤ Q.matchOrder → interpolationRealForm w (D.jet a) = 0)
    (htarget : interpolationComplexForm w D.target = (interpolationRealForm w b : ℂ)) :
    ∀ z, interpolationComplexForm w (I.test.value z) =
      (interpolationRealForm w b : ℂ) := by
  have hinitial := interpolation_selected_initial_affine D w hc I hzero hjet
  have hformula (z : ℂ) : I.test.value z =
      interpolationInitial D c c₀ I.coefficient z +
      interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder) z •
        (fun j => (I.evenCorrection j : ℂ)) +
      interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder) z •
        (fun j => (I.oddCorrection j : ℂ)) := by
    ext j
    rw [I.formula]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hsum : (interpolationRealForm w I.evenCorrection : ℂ) *
        (evenDen c c₀ D.height Q.lowerOrder : ℂ) +
      (interpolationRealForm w I.oddCorrection : ℂ) *
        ((oddDen c c₀ D.height Q.lowerOrder : ℂ) * Complex.I) = 0 := by
    have h := congrArg (interpolationComplexForm w) I.target
    rw [hformula] at h
    simp only [map_add, map_smul, interpolationComplexForm_real, smul_eq_mul] at h
    rw [hinitial, htarget] at h
    simp only [interpolationBasis_eq, interpolationPoint_sub, basisC_even_I, basisC_odd_I] at h
    linear_combination h
  have hpositive : 0 < c * |D.height| := mul_pos hc (abs_pos.mpr D.height_ne)
  have he : evenDen c c₀ D.height Q.lowerOrder ≠ 0 :=
    abs_pos.mp ((pow_pos hpositive _).trans_le
      (abs_evenDen_ge (c₀ := c₀) hc Q.lowerOrder hheight))
  have ho : oddDen c c₀ D.height Q.lowerOrder ≠ 0 :=
    abs_pos.mp ((pow_pos hpositive _).trans_le
      (abs_oddDen_ge (c₀ := c₀) hc Q.lowerOrder hheight))
  have heq : interpolationRealForm w I.evenCorrection *
      evenDen c c₀ D.height Q.lowerOrder = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re hsum
  have hoq : interpolationRealForm w I.oddCorrection *
      oddDen c c₀ D.height Q.lowerOrder = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hsum
  have hev := (mul_eq_zero.mp heq).resolve_right he
  have hod := (mul_eq_zero.mp hoq).resolve_right ho
  intro z
  rw [hformula, map_add, map_add, map_smul, map_smul,
    interpolationComplexForm_real, interpolationComplexForm_real, hev, hod,
    Complex.ofReal_zero, smul_zero, smul_zero, add_zero, add_zero]
  exact hinitial z

end Hilbert16.InversePackets.DatumEstimates
