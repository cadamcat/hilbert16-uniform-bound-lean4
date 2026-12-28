import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
/-! # The real affine rows of an auxiliary interpolation correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.InversePackets.DatumEstimates

open private auxiliaryInterpolationBasis_at_height from Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation

/-- An auxiliary correction whose target belongs to a real row kernel
stays in that kernel everywhere. At the second height the even term is real
and the odd term is purely imaginary, and both scalar factors are nonzero.
Source: `04-calculus.tex:695–745,775–784`. -/
theorem initialAuxiliaryCorrection_rowKernel
    {n : ℕ} (w ev od : Space n) (c c₀ u h g : ℝ) (r : ℕ)
    (scale : 0 < c) (nonzero : g ≠ 0) (pole : |c * g| < Real.pi / 2)
    (separated : Real.tan (c * h) ^ 2 ≠ Real.tan (c * g) ^ 2) :
    let correction := fun z j =>
      (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationEven r) z +
      (od j : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r) z
    interpolationComplexForm w (correction ((u : ℂ) + Complex.I * g)) = 0 →
    ∀ z, interpolationComplexForm w (correction z) = 0 := by
  intro correction kernel
  let e := interpolationRealForm w ev
  let o := interpolationRealForm w od
  have row (z : ℂ) : interpolationComplexForm w (correction z) =
      (e : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationEven r) z +
      (o : ℂ) * auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r) z := by
    let B₀ := auxiliaryInterpolationBasis c c₀ u h (interpolationEven r) z
    let B₁ := auxiliaryInterpolationBasis c c₀ u h (interpolationOdd r) z
    have formula : correction z = B₀ • (fun j => (ev j : ℂ)) + B₁ • (fun j => (od j : ℂ)) := by
      funext j
      simp only [correction, B₀, B₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [formula, map_add, map_smul, map_smul, interpolationComplexForm_real, interpolationComplexForm_real]
    simp only [smul_eq_mul, e, o, B₀, B₁, mul_comm]
  let σ := Real.tan (c * h) ^ 2 - Real.tan (c * g) ^ 2
  have σne : σ ≠ 0 := sub_ne_zero.mpr separated
  have power (d : ℕ) : 0 < (c * |g|) ^ d := pow_pos (mul_pos scale (abs_pos.mpr nonzero)) d
  have evenNe := abs_pos.mp ((power _).trans_le (abs_evenDen_ge (c₀ := c₀) scale r pole))
  have oddNe := abs_pos.mp ((power _).trans_le (abs_oddDen_ge (c₀ := c₀) scale r pole))
  rw [row, auxiliaryInterpolationBasis_at_height, auxiliaryInterpolationBasis_at_height,
    basisC_even_I, basisC_odd_I] at kernel
  have parts : (↑(e * evenDen c c₀ g r * σ) : ℂ) +
      (↑(o * oddDen c c₀ g r * σ) : ℂ) * Complex.I = 0 := by
    push_cast
    convert kernel using 1
    dsimp only [σ]
    ring
  have evenZero : e * evenDen c c₀ g r * σ = 0 := by
    simpa using congrArg Complex.re parts
  have oddZero : o * oddDen c c₀ g r * σ = 0 := by
    simpa using congrArg Complex.im parts
  have ez : e = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp evenZero).resolve_right σne)).resolve_right evenNe
  have oz : o = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp oddZero).resolve_right σne)).resolve_right oddNe
  intro z
  rw [row, ez, oz]
  simp

#print axioms initialAuxiliaryCorrection_rowKernel

end Hilbert16.FramePolynomial.ChartRoomAssembly
