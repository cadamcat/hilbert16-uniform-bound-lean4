import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Evaluation of separated clock monomials -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem nat_parts_zpow (z : ℂ) (hz : z ≠ 0) (e : ℤ) :
    z ^ e.toNat * (z⁻¹) ^ (-e).toNat = z ^ e := by
  rw [← zpow_natCast, inv_pow, ← zpow_natCast, ← div_eq_mul_inv, ← zpow_sub₀ hz]
  congr 1
  omega

theorem separated_power_identity (L H : ℂ) (hL : L ≠ 0) (hH : H ≠ 0)
    (l : ℕ) (e : ℤ) :
    L ^ ((l : ℤ) - e).toNat * (L⁻¹) ^ (e - l).toNat *
        H ^ e.toNat * (H⁻¹) ^ (-e).toNat = L ^ l * (H / L) ^ e := by
  have hparts : e - (l : ℤ) = -((l : ℤ) - e) := by omega
  rw [hparts, nat_parts_zpow L hL]
  rw [mul_assoc, nat_parts_zpow H hH, div_zpow, div_eq_mul_inv,
    zpow_sub₀ hL, zpow_natCast]
  ring

theorem separated_exp_identity (c₀ ν : ℝ) (B : ℚ) (L W : ℂ) :
    Complex.exp (-((ν - (B : ℝ) * c₀ : ℝ) : ℂ) * L - (B : ℂ) * W) =
      Complex.exp (-(ν : ℂ) * L - (B : ℂ) * (W - (c₀ : ℂ) * L)) := by
  congr 1
  push_cast
  ring

theorem separated_monomial_charge {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) :
    let μ := mixedSeparatedMonomial c₀ (some (ν, B, l, e))
    μ.rate 0 + c₀ * μ.rate 1 = (ν : ℝ) ∧ μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 := by
  dsimp [mixedSeparatedMonomial]
  constructor
  · ring
  · exact ⟨rfl, rfl⟩

theorem separated_monomial_value {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) (L W : ℂ)
    (hL : L ≠ 0) (hH : W - (c₀ : ℂ) * L ≠ 0) :
    let μ := mixedSeparatedMonomial c₀ (some (ν, B, l, e))
    Complex.exp (-(μ.rate 0 : ℂ) * L - (μ.rate 1 : ℂ) * W) *
        L ^ μ.clockPower 0 * (L⁻¹) ^ μ.inversePower 0 *
        (W - (c₀ : ℂ) * L) ^ μ.detuningPower *
        ((W - (c₀ : ℂ) * L)⁻¹) ^ μ.inverseDetuningPower =
      Complex.exp (-((ν : ℝ) : ℂ) * L - (B : ℂ) * (W - (c₀ : ℂ) * L)) *
        L ^ l * ((W - (c₀ : ℂ) * L) / L) ^ e := by
  dsimp [mixedSeparatedMonomial]
  rw [separated_exp_identity]
  have hp := separated_power_identity L (W - (c₀ : ℂ) * L) hL hH l e
  calc _ = Complex.exp (-((ν : ℝ) : ℂ) * L - (B : ℂ) * (W - (c₀ : ℂ) * L)) *
        (L ^ ((l : ℤ) - e).toNat * (L⁻¹) ^ (e - l).toNat *
          (W - (c₀ : ℂ) * L) ^ e.toNat * ((W - (c₀ : ℂ) * L)⁻¹) ^ (-e).toNat) := by ring
    _ = _ := by rw [hp]; ring

end Hilbert16.MixedLayers.MixedSepExpansion
