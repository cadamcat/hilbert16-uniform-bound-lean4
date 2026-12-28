import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.RecipeNumbering
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # The eleven-piece derivative rule for separated clock monomials -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem hasDerivAt_inverse_power {f : ℂ → ℂ} {f' x : ℂ} (hf : HasDerivAt f f' x)
    (hne : f x ≠ 0) (n : ℕ) :
    HasDerivAt (fun t => (f t)⁻¹ ^ n) (-(n : ℂ) * f' * (f x)⁻¹ ^ (n + 1)) x := by
  apply ((hf.inv hne).pow n).congr_deriv
  simp only [Pi.inv_apply, div_eq_mul_inv, inv_pow]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

theorem monomialValue_hasDerivAt (c₀ vL vW : ℝ) (μ : MixedMonomial)
    (hslope : μ.slope = c₀) (hWpow : μ.clockPower 1 = 0) (hWinv : μ.inversePower 1 = 0)
    (L W : ℂ) (hL : L ≠ 0) (hH : W - (c₀ : ℂ) * L ≠ 0) :
    HasDerivAt (fun t : ℂ => monomialValue c₀ (L + t * (vL : ℂ)) (W + t * (vW : ℂ)) μ)
      (∑ k : Fin 11, mixedMonomialFactor μ vL vW k *
        monomialValue c₀ L W (mixedMonomialShift μ k)) 0 := by
  have hLd : HasDerivAt (fun t : ℂ => L + t * (vL : ℂ)) (vL : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (vL : ℂ)).const_add L
  have hWd : HasDerivAt (fun t : ℂ => W + t * (vW : ℂ)) (vW : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (vW : ℂ)).const_add W
  have hHd : HasDerivAt (fun t : ℂ =>
      (W + t * (vW : ℂ)) - (c₀ : ℂ) * (L + t * (vL : ℂ)))
      ((vW : ℂ) - (c₀ : ℂ) * (vL : ℂ)) 0 := hWd.sub (hLd.const_mul _)
  have he : HasDerivAt (fun t : ℂ => Complex.exp
      (-(μ.rate 0 : ℂ) * (L + t * (vL : ℂ)) - (μ.rate 1 : ℂ) * (W + t * (vW : ℂ))))
      (Complex.exp (-(μ.rate 0 : ℂ) * L - (μ.rate 1 : ℂ) * W) *
        (-(μ.rate 0 : ℂ) * (vL : ℂ) - (μ.rate 1 : ℂ) * (vW : ℂ))) 0 := by
    simpa using ((hLd.const_mul (-(μ.rate 0 : ℂ))).sub
      (hWd.const_mul (μ.rate 1 : ℂ))).cexp
  have hLP : HasDerivAt (fun t : ℂ => (L + t * (vL : ℂ)) ^ μ.clockPower 0)
      ((μ.clockPower 0 : ℂ) * L ^ (μ.clockPower 0 - 1) * (vL : ℂ)) 0 := by
    simpa using! hLd.fun_pow (μ.clockPower 0)
  have hLI : HasDerivAt (fun t : ℂ => (L + t * (vL : ℂ))⁻¹ ^ μ.inversePower 0)
      (-(μ.inversePower 0 : ℂ) * (vL : ℂ) * L⁻¹ ^ (μ.inversePower 0 + 1)) 0 := by
    simpa using hasDerivAt_inverse_power hLd (by simpa using hL) (μ.inversePower 0)
  have hHP : HasDerivAt (fun t : ℂ =>
      ((W + t * (vW : ℂ)) - (c₀ : ℂ) * (L + t * (vL : ℂ))) ^ μ.detuningPower)
      ((μ.detuningPower : ℂ) * (W - (c₀ : ℂ) * L) ^ (μ.detuningPower - 1) *
        ((vW : ℂ) - (c₀ : ℂ) * (vL : ℂ))) 0 := by
    simpa using! hHd.fun_pow μ.detuningPower
  have hHI : HasDerivAt (fun t : ℂ =>
      ((W + t * (vW : ℂ)) - (c₀ : ℂ) * (L + t * (vL : ℂ)))⁻¹ ^ μ.inverseDetuningPower)
      (-(μ.inverseDetuningPower : ℂ) * ((vW : ℂ) - (c₀ : ℂ) * (vL : ℂ)) *
        (W - (c₀ : ℂ) * L)⁻¹ ^ (μ.inverseDetuningPower + 1)) 0 := by
    simpa using hasDerivAt_inverse_power hHd (by simpa using hH) μ.inverseDetuningPower
  apply ((((he.mul hLP).mul hLI).mul hHP).mul hHI).congr_deriv
  simp only [zero_mul, add_zero]
  simp [Fin.sum_univ_succ, mixedMonomialFactor, mixedMonomialShift, monomialValue,
    hWpow, hWinv, hslope, Function.update]
  <;> ring

end Hilbert16.MixedLayers.MixedSepExpansion
