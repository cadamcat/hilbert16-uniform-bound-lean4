import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.AuxiliaryTerms
import Hilbert16.MixedLayers.SeparatedRecipe
/-! # The geometric tail of an auxiliary separated monomial -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def auxiliaryExponential (c₀ ν : ℝ) (B : ℚ) (z : Fin 6 → ℂ) : ℂ :=
  Complex.exp (-((ν - (B : ℝ) * c₀ : ℝ) : ℂ) * z 0 - (B : ℂ) * z 1)

theorem auxiliaryMonomial_tail {S : MixedSpec} (c₀ : ℝ) (ν : mixedTreeChargeSet S c₀)
    (B : ℚ) (l : ℕ) (e : ℤ) (hle : (l : ℤ) ≤ e) (z : Fin 6 → ℂ) (hz : z 3 ≠ 0) :
    auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e))) =
      auxiliaryExponential c₀ ν B z * z 3 ^ l * (z 4 / z 3) ^ e.toNat := by
  have h1 : ((l : ℤ) - e).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  have h2 : (-e).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  have hn : e.toNat = (e - (l : ℤ)).toNat + l := by omega
  have hc : z 3 ^ l * (z 3)⁻¹ ^ e.toNat = (z 3)⁻¹ ^ (e - l).toNat := by
    rw [hn, pow_add]
    calc
      _ = (z 3)⁻¹ ^ (e - (l : ℤ)).toNat * (z 3 ^ l * (z 3)⁻¹ ^ l) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  have he : Complex.exp (-(((ν : ℝ) - (B : ℝ) * c₀ : ℝ) : ℂ) * z 0 -
      ((B : ℝ) : ℂ) * z 1) = auxiliaryExponential c₀ ν B z := by
    unfold auxiliaryExponential
    congr 1
  change Complex.exp (-(((ν : ℝ) - (B : ℝ) * c₀ : ℝ) : ℂ) * z 0 - ((B : ℝ) : ℂ) * z 1) *
    z 2 ^ ((l : ℤ) - e).toNat * (z 3)⁻¹ ^ (e - l).toNat *
    z 4 ^ e.toNat * (z 5)⁻¹ ^ (-e).toNat = _
  rw [he, h1, h2]
  simp only [pow_zero, mul_one, div_pow, div_eq_mul_inv, ← inv_pow]
  calc
    _ = auxiliaryExponential c₀ ν B z *
        z 4 ^ e.toNat * ((z 3)⁻¹ ^ (e - (l : ℤ)).toNat) := by ring
    _ = _ := by rw [← hc]; ring

theorem auxiliaryMonomial_tail_bound {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) (hle : (l : ℤ) ≤ e)
    (z : Fin 6 → ℂ) (hz : z 3 ≠ 0) {r : ℝ} (hr : ‖z 4 / z 3‖ ≤ r) :
    ‖auxiliaryMonomial z (mixedSeparatedMonomial c₀ (some (ν, B, l, e)))‖ ≤
      ‖auxiliaryExponential c₀ ν B z‖ * ‖z 3‖ ^ l * r ^ e.toNat := by
  rw [auxiliaryMonomial_tail c₀ ν B l e hle z hz, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) (by positivity)

end Hilbert16.MixedLayers.MixedSepExpansion
