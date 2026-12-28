import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.MonomialDerivative
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Each clock slot is a derivative in an independent factor -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem auxiliaryMonomial_hasDerivAt (c₀ vL vW : ℝ) (μ : MixedMonomial)
    (hslope : μ.slope = c₀) (hWpow : μ.clockPower 1 = 0) (hWinv : μ.inversePower 1 = 0)
    (z : Fin 6 → ℂ) (hL : z 3 ≠ 0) (hH : z 5 ≠ 0) (k : Fin 11) :
    HasDerivAt (fun t : ℂ => auxiliaryMonomial (z + t • auxiliaryClockDirection c₀ vL vW k) μ)
      (mixedMonomialFactor μ vL vW k * auxiliaryMonomial z (mixedMonomialShift μ k)) 0 := by
  let d := auxiliaryClockDirection c₀ vL vW k
  have hc (j : Fin 6) : HasDerivAt (fun t : ℂ => z j + t * d j) (d j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (d j)).const_add (z j)
  have he : HasDerivAt (fun t : ℂ => Complex.exp
      (-(μ.rate 0 : ℂ) * (z 0 + t * d 0) - (μ.rate 1 : ℂ) * (z 1 + t * d 1)))
      (Complex.exp (-(μ.rate 0 : ℂ) * z 0 - (μ.rate 1 : ℂ) * z 1) *
        (-(μ.rate 0 : ℂ) * d 0 - (μ.rate 1 : ℂ) * d 1)) 0 := by
    simpa using (((hc 0).const_mul (-(μ.rate 0 : ℂ))).sub
      ((hc 1).const_mul (μ.rate 1 : ℂ))).cexp
  have hLP : HasDerivAt (fun t : ℂ => (z 2 + t * d 2) ^ μ.clockPower 0)
      ((μ.clockPower 0 : ℂ) * z 2 ^ (μ.clockPower 0 - 1) * d 2) 0 := by
    simpa using! (hc 2).fun_pow (μ.clockPower 0)
  have hLI : HasDerivAt (fun t : ℂ => (z 3 + t * d 3)⁻¹ ^ μ.inversePower 0)
      (-(μ.inversePower 0 : ℂ) * d 3 * (z 3)⁻¹ ^ (μ.inversePower 0 + 1)) 0 := by
    simpa using hasDerivAt_inverse_power (hc 3) (by simpa using hL) (μ.inversePower 0)
  have hHP : HasDerivAt (fun t : ℂ => (z 4 + t * d 4) ^ μ.detuningPower)
      ((μ.detuningPower : ℂ) * z 4 ^ (μ.detuningPower - 1) * d 4) 0 := by
    simpa using! (hc 4).fun_pow μ.detuningPower
  have hHI : HasDerivAt (fun t : ℂ => (z 5 + t * d 5)⁻¹ ^ μ.inverseDetuningPower)
      (-(μ.inverseDetuningPower : ℂ) * d 5 * (z 5)⁻¹ ^ (μ.inverseDetuningPower + 1)) 0 := by
    simpa using hasDerivAt_inverse_power (hc 5) (by simpa using hH) μ.inverseDetuningPower
  have hh := (((he.fun_mul hLP).fun_mul hLI).fun_mul hHP).fun_mul hHI
  simp only [zero_mul, add_zero] at hh
  change HasDerivAt (fun t : ℂ =>
    Complex.exp (-(μ.rate 0 : ℂ) * (z 0 + t * d 0) - (μ.rate 1 : ℂ) * (z 1 + t * d 1)) *
      (z 2 + t * d 2) ^ μ.clockPower 0 * (z 3 + t * d 3)⁻¹ ^ μ.inversePower 0 *
      (z 4 + t * d 4) ^ μ.detuningPower * (z 5 + t * d 5)⁻¹ ^ μ.inverseDetuningPower) _ 0
  apply hh.congr_deriv
  fin_cases k <;>
    simp [d, auxiliaryClockDirection, mixedMonomialFactor, mixedMonomialShift,
      auxiliaryMonomial, hWpow, hWinv, hslope, Function.update] <;> ring

end Hilbert16.MixedLayers.MixedSepExpansion
