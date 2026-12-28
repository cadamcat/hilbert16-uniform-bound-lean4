import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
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
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
/-! # Affine relations of the constructed finite-bump interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The initial common-basis formula preserves an affine equation when its
coefficient vectors satisfy the corresponding homogeneous equation.
Source: 04-calculus.tex:715–727. -/
theorem interpolation_initial_affine (D : OrdinaryInterpolationDatum Q) (w : Space n)
    (c c₀ : ℝ) (coeff : ℕ → Space n)
    (hδ : interpolationRealForm w (D.jet 0 - b) = 0)
    (hcoeff : ∀ a, a ≤ Q.matchOrder → interpolationRealForm w (coeff a) = 0)
    (z : ℂ) :
    interpolationComplexForm w (interpolationInitial D c c₀ coeff z) =
      (interpolationRealForm w b : ℂ) := by
  have hformula : interpolationInitial D c c₀ coeff z =
      (fun j => (b j : ℂ)) +
      interpolationBump c₀ D.anchor z • (fun j => ((D.jet 0 - b) j : ℂ)) +
      ∑ a ∈ Finset.range (Q.matchOrder + 1),
        if a = 0 then 0 else
          interpolationBasis c c₀ D.anchor a z • (fun j => (coeff a j : ℂ)) := by
    ext j
    simp only [interpolationInitial, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Complex.ofReal_sub, Finset.sum_apply, Pi.zero_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp [mul_comm]
  rw [hformula, map_add, map_add, map_smul, map_sum]
  have hsum : (∑ a ∈ Finset.range (Q.matchOrder + 1),
      interpolationComplexForm w (if a = 0 then 0 else
        interpolationBasis c c₀ D.anchor a z • (fun j => (coeff a j : ℂ)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    split_ifs
    · exact map_zero _
    · rw [map_smul, interpolationComplexForm_real, hcoeff a (by simpa using ha)]
      simp
  rw [hsum, interpolationComplexForm_real, interpolationComplexForm_real, hδ]
  simp

/-- The two target corrections preserve the same affine equation when both
real correction vectors are in its homogeneous kernel.
Source: 04-calculus.tex:729–745. -/
theorem interpolation_formula_affine (D : OrdinaryInterpolationDatum Q) (w : Space n)
    (c c₀ : ℝ) (coeff : ℕ → Space n) (ev od : Space n)
    (hδ : interpolationRealForm w (D.jet 0 - b) = 0)
    (hcoeff : ∀ a, a ≤ Q.matchOrder → interpolationRealForm w (coeff a) = 0)
    (hev : interpolationRealForm w ev = 0) (hod : interpolationRealForm w od = 0)
    (z : ℂ) :
    interpolationComplexForm w (iFun D c c₀ coeff ev od z) =
      (interpolationRealForm w b : ℂ) := by
  have hformula : iFun D c c₀ coeff ev od z =
      interpolationInitial D c c₀ coeff z +
      interpolationBasis c c₀ D.anchor (interpolationEven Q.lowerOrder) z •
        (fun j => (ev j : ℂ)) +
      interpolationBasis c c₀ D.anchor (interpolationOdd Q.lowerOrder) z •
        (fun j => (od j : ℂ)) := by
    ext j
    simp [iFun, mul_comm]
  rw [hformula, map_add, map_add, map_smul, map_smul,
    interpolationComplexForm_real, interpolationComplexForm_real, hev, hod,
    Complex.ofReal_zero, smul_zero, smul_zero, add_zero, add_zero]
  exact interpolation_initial_affine D w c c₀ coeff hδ hcoeff z

/-- The actual triangular solve and target correction preserve every real
affine relation shared by the input germ, jets and target. No choice of a
separate interpolant is made for the relation.
Source: 04-calculus.tex:715–745. -/
theorem interpolation_value_affine (D : OrdinaryInterpolationDatum Q) (w : Space n)
    (c₀ : ℝ)
    (hzero : interpolationRealForm w (D.jet 0) = interpolationRealForm w b)
    (hjet : ∀ a, 0 < a → a ≤ Q.matchOrder → interpolationRealForm w (D.jet a) = 0)
    (htarget : interpolationComplexForm w D.target = (interpolationRealForm w b : ℂ))
    (z : ℂ) :
    interpolationComplexForm w (iValue Q D c₀ z) = (interpolationRealForm w b : ℂ) := by
  have hδ : interpolationRealForm w (D.jet 0 - b) = 0 := by
    rw [map_sub, hzero, sub_self]
  have hcoeff := interpolation_jetCoeff_kernel (interpolationRealForm w)
    (iScale Q) c₀ D.jet (D.jet 0 - b) Q.matchOrder hδ hjet
  have hinitial (v : ℂ) :
      interpolationComplexForm w (iFun D (iScale Q) c₀ (iCoeff Q D c₀) 0 0 v) =
        (interpolationRealForm w b : ℂ) :=
    interpolation_formula_affine D w (iScale Q) c₀ (iCoeff Q D c₀) 0 0 hδ hcoeff
      (map_zero _) (map_zero _) v
  have hdefect : interpolationComplexForm w (iDefect Q D c₀) = 0 := by
    rw [iDefect, map_sub, htarget, hinitial, sub_self]
  have hev : interpolationRealForm w (iEv Q D c₀) = 0 := by
    have hvec : iEv Q D c₀ =
        (evenDen (iScale Q) c₀ D.height Q.lowerOrder)⁻¹ •
          (fun j => (iDefect Q D c₀ j).re) := by
      ext j
      simp [iEv, evenCorr, div_eq_mul_inv, mul_comm]
    rw [hvec, map_smul, ← interpolationComplexForm_re, hdefect]
    simp
  have hod : interpolationRealForm w (iOd Q D c₀) = 0 := by
    have hvec : iOd Q D c₀ =
        (oddDen (iScale Q) c₀ D.height Q.lowerOrder)⁻¹ •
          (fun j => (iDefect Q D c₀ j).im) := by
      ext j
      simp [iOd, oddCorr, div_eq_mul_inv, mul_comm]
    rw [hvec, map_smul, ← interpolationComplexForm_im, hdefect]
    simp
  exact interpolation_formula_affine D w (iScale Q) c₀ (iCoeff Q D c₀)
    (iEv Q D c₀) (iOd Q D c₀) hδ hcoeff hev hod z

/-- The concrete bounded interpolant retains all affine equations of its
input data, with its original strip, bounds, target and lower jets.
Source: 04-calculus.tex:695–745. -/
theorem interpolation_interpolant_affine (D : OrdinaryInterpolationDatum Q) (w : Space n)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q)
    (hh : |D.height| < iRadius Q) (hamp : interpolationAmplitude D c₀ < iRadius Q)
    (hzero : interpolationRealForm w (D.jet 0) = interpolationRealForm w b)
    (hjet : ∀ a, 0 < a → a ≤ Q.matchOrder → interpolationRealForm w (D.jet a) = 0)
    (htarget : interpolationComplexForm w D.target = (interpolationRealForm w b : ℂ)) :
    ∀ z, interpolationComplexForm w ((iInterpolant Q D hc₀ hc₀c hh hamp).test.value z) =
      (interpolationRealForm w b : ℂ) :=
  interpolation_value_affine D w c₀ hzero hjet htarget

end Hilbert16.InversePackets.DatumEstimates
