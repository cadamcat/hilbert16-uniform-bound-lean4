import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastValueAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A single term of a nonnegative weighted sum is at most the total, so dividing out the positive
amplitude power gives a coefficient bound with the inverse amplitude power. -/
private theorem fastTaylorFalse_coeff_le_of_tsum {ι : Type*} {f : ι → ℂ} {d : ι → ℕ} {a T : ℝ}
    (ha : 0 < a) (hs : Summable (fun μ => ‖f μ‖ * a ^ d μ))
    (hT : (∑' μ, ‖f μ‖ * a ^ d μ) ≤ T) (μ : ι) :
    ‖f μ‖ ≤ T * a⁻¹ ^ d μ := by
  have hnn : ∀ ν, 0 ≤ ‖f ν‖ * a ^ d ν := fun ν => mul_nonneg (norm_nonneg _) (pow_nonneg ha.le _)
  have hle : ‖f μ‖ * a ^ d μ ≤ T := (hs.le_tsum μ (fun ν _ => hnn ν)).trans hT
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ha _)]
  exact hle

/-- The meromorphic array estimate gives an individual coefficient bound with a common polynomial.
Choose `K,p` from `Φ.meromorphic_bounds M hM`. At margin `δ/8`, each nonnegative weighted
coefficient is at most the summable weighted sum. Divide by the positive amplitude power,
rewrite its inverse as `Φ.amplitude⁻¹^degree`, and enlarge the ratio norm to `2*W`.
The remaining scalar identity is `(δ/8)⁻¹ = 8*δ⁻¹`.
Source: `08-mixed.tex:553–570,607–610,1299–1303`. -/
theorem fastTaylorFalse_meromorphic_coeff {S : MixedSpec}
    (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (K : ℝ) (p : ℕ), 0 < K ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (W δ : ℝ),
      1 ≤ W → 0 < δ → δ ≤ 1 → ∀ x : MixedChartParameter S,
      x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius) → ‖x.1‖ ≤ 2 * W →
      mixedChartPoleMargin S M x (δ / 8) →
      (∀ μ, ‖(Φ.chart N M hN hM).inputConstant μ x‖ ≤
        K * (1 + 2 * W + 8 * δ⁻¹) ^ p * Φ.amplitude⁻¹ ^ additiveFastDegree μ) ∧
      (∀ degree : ℕ, 1 ≤ degree → degree ≤ M → ∀ μ,
        ‖(Φ.chart N M hN hM).fiber degree μ x‖ ≤
          K * (1 + 2 * W + 8 * δ⁻¹) ^ p * Φ.amplitude⁻¹ ^ additiveFastDegree μ) := by
  obtain ⟨K, p, hK, hbd⟩ := Φ.meromorphic_bounds M hM
  refine ⟨K, p, hK, ?_⟩
  intro N hN W δ _hW hδ hδ1 x hx hWx hmargin
  have hδ8 : 0 < δ / 8 := div_pos hδ (by norm_num)
  have hδ8le : δ / 8 ≤ 1 := by linarith
  obtain ⟨hsum, htsum, hfib⟩ := hbd N hN x (δ / 8) hx hδ8 hδ8le hmargin
  have hinv : (δ / 8)⁻¹ = 8 * δ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hnn : 0 ≤ 1 + ‖x.1‖ + (δ / 8)⁻¹ := by
    have h1 : 0 ≤ (δ / 8)⁻¹ := inv_nonneg.mpr hδ8.le
    have h2 : 0 ≤ ‖x.1‖ := norm_nonneg _
    linarith
  have hle : 1 + ‖x.1‖ + (δ / 8)⁻¹ ≤ 1 + 2 * W + 8 * δ⁻¹ := by
    rw [hinv]
    linarith
  have hB : K * (1 + ‖x.1‖ + (δ / 8)⁻¹) ^ p ≤ K * (1 + 2 * W + 8 * δ⁻¹) ^ p :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle p) hK.le
  refine ⟨fun μ => ?_, fun degree h1 hdeg μ => ?_⟩
  · exact fastTaylorFalse_coeff_le_of_tsum (f := fun ν => (Φ.chart N M hN hM).inputConstant ν x)
      (d := additiveFastDegree) Φ.amplitude_positive hsum (htsum.trans hB) μ
  · exact fastTaylorFalse_coeff_le_of_tsum (f := fun ν => (Φ.chart N M hN hM).fiber degree ν x)
      (d := additiveFastDegree) Φ.amplitude_positive (hfib degree h1 hdeg).1
      ((hfib degree h1 hdeg).2.trans hB) μ

end Hilbert16.MixedLayers
