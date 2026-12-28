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
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.ImplicitRoots.InterpolationTerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedCoefficients
/-! # The scalar formula of every selected ordinary interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped BigOperators

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The scalar triangular solve and the two real corrections give one
coordinatewise formula, independent of the selected bounds certificate.
Source: 04-calculus.tex:715–745. -/
def canonicalInterpolationValue (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ)
    (z : ℂ) : ComplexSpace n :=
  let coeff := jetCoeff c c₀ D.jet (D.jet 0 - b)
  let defect := D.target - interpolationInitial D c c₀ coeff (interpolationPoint D)
  iFun D c c₀ coeff (evenCorr c c₀ D.height Q.lowerOrder defect)
    (oddCorr c c₀ D.height Q.lowerOrder defect) z

/-- The unused coefficient at zero does not affect the initial formula.
Every positive coefficient is the actual triangular solve.
Source: 04-calculus.tex:715–727. -/
theorem interpolation_selected_initial_eq (D : OrdinaryInterpolationDatum Q)
    {c c₀ C : ℝ} (hc : 0 < c) (I : LowerJetInterpolant Q D c c₀ C) :
    interpolationInitial D c c₀ I.coefficient =
      interpolationInitial D c c₀ (jetCoeff c c₀ D.jet (D.jet 0 - b)) := by
  funext z j
  dsimp only [interpolationInitial]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz : a = 0
  · simp only [hz, ite_true]
  · simp only [ite_eq_right hz]
    rw [interpolation_selected_positive_coefficients D hc I a
      (Nat.pos_of_ne_zero hz) (by simpa using ha)]

/-- The real and imaginary target equations determine the two correction
vectors of the same selected interpolant.
Source: 04-calculus.tex:729–745. -/
theorem interpolation_selected_corrections (D : OrdinaryInterpolationDatum Q)
    {c c₀ C : ℝ} (hc : 0 < c) (I : LowerJetInterpolant Q D c c₀ C)
    (hheight : |c * D.height| < Real.pi / 2) :
    let defect := D.target - interpolationInitial D c c₀
      (jetCoeff c c₀ D.jet (D.jet 0 - b)) (interpolationPoint D)
    I.evenCorrection = evenCorr c c₀ D.height Q.lowerOrder defect ∧
      I.oddCorrection = oddCorr c c₀ D.height Q.lowerOrder defect := by
  dsimp only
  have hpositive : 0 < c * |D.height| := mul_pos hc (abs_pos.mpr D.height_ne)
  have he : evenDen c c₀ D.height Q.lowerOrder ≠ 0 :=
    abs_pos.mp ((pow_pos hpositive _).trans_le
      (abs_evenDen_ge (c₀ := c₀) hc Q.lowerOrder hheight))
  have ho : oddDen c c₀ D.height Q.lowerOrder ≠ 0 :=
    abs_pos.mp ((pow_pos hpositive _).trans_le
      (abs_oddDen_ge (c₀ := c₀) hc Q.lowerOrder hheight))
  have htarget (j : Fin n) := congrFun I.target j
  have hsum (j : Fin n) :
      (I.evenCorrection j : ℂ) * (evenDen c c₀ D.height Q.lowerOrder : ℂ) +
        (I.oddCorrection j : ℂ) *
          ((oddDen c c₀ D.height Q.lowerOrder : ℂ) * Complex.I) =
      D.target j - interpolationInitial D c c₀
        (jetCoeff c c₀ D.jet (D.jet 0 - b)) (interpolationPoint D) j := by
    have h := htarget j
    rw [I.formula, interpolation_selected_initial_eq D hc I,
      interpolationBasis_eq, interpolationPoint_sub, basisC_even_I,
      interpolationBasis_eq, interpolationPoint_sub, basisC_odd_I] at h
    linear_combination h
  constructor
  · ext j
    dsimp only [evenCorr, Pi.sub_apply]
    apply (eq_div_iff he).mpr
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re (hsum j)
  · ext j
    dsimp only [oddCorr, Pi.sub_apply]
    apply (eq_div_iff ho).mpr
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im (hsum j)

/-- All selected interpolants with the given scalar scales have the same
explicit formula. Neither a new interpolant nor new bounds are chosen.
Source: 04-calculus.tex:715–745. -/
theorem interpolation_selected_formula (D : OrdinaryInterpolationDatum Q)
    {c c₀ C : ℝ} (hc : 0 < c) (I : LowerJetInterpolant Q D c c₀ C)
    (hheight : |c * D.height| < Real.pi / 2) :
    I.test.value = canonicalInterpolationValue D c c₀ := by
  obtain ⟨he, ho⟩ := interpolation_selected_corrections D hc I hheight
  funext z j
  rw [I.formula, interpolation_selected_initial_eq D hc I, he, ho]
  rfl

end Hilbert16.InversePackets.DatumEstimates
