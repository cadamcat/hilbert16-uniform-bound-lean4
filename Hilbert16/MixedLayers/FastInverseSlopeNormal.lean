import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastRecipe
/-! # Inverse-slope normality of coefficient families -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A family of functions of the slope and of the ordinary point is inverse-slope normal on fixed
radii: each member, read in the inverse slope, extends analytically across zero on the product of a
disk, which may depend on the member, with the fixed ordinary room; and for each fixed inverse-slope
degree the normalized coefficients have a common majorant, summable against the fixed fast radius.
Source: `08-mixed.tex:1084–1118,1130–1135`. -/
def InverseSlopeNormal (S : MixedSpec) {ι : Type} (d : ι → ℕ) (rE rv reta : ℝ)
    (f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ) : Prop :=
  (∀ i, ∃ rho : ℝ, 0 < rho ∧ ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) rho ×ˢ fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) rho → h ≠ 0 → y ∈ fastEndpointOrdinaryRoom S rv reta →
        g (h, y) = f i h⁻¹ y) ∧
    ∀ p : ℕ, ∃ B : ι → ℝ, (∀ i, 0 ≤ B i) ∧ Summable (fun i => B i * rE ^ d i) ∧
      ∀ i y, y ∈ fastEndpointOrdinaryRoom S rv reta →
        ‖iteratedDeriv p (fastInfinityExtension (fun c => f i c y)) 0 / (p.factorial : ℂ)‖ ≤ B i

end Hilbert16.MixedLayers
