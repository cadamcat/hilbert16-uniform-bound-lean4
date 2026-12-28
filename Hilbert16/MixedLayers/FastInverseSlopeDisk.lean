import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
/-! # Inverse-slope disk data with a degree-proportional radius -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Disk data of a family at a fixed constant `c` and fixed majorants `A`: each member, read in the inverse slope,
extends analytically across zero on the disk of radius `c / (d i + 1)` times the ordinary room, is bounded there by
`A i`, and the majorants are summable against `(3/2) rE` to the degree. The disk radius shrinking linearly in the
degree is what makes the inverse-slope coefficients Gevrey-1 with a rate depending on `c` only.
Source: `08-mixed.tex:1073–1137`. -/
def InverseSlopeDisk (S : MixedSpec) {ι : Type} (d : ι → ℕ) (c rE rv reta : ℝ) (A : ι → ℝ)
    (f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ) : Prop :=
  (∀ i, 0 ≤ A i) ∧ Summable (fun i => A i * (3 / 2 * rE) ^ d i) ∧
    (∀ i, ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((d i : ℝ) + 1)) ×ˢ fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) (c / ((d i : ℝ) + 1)) → h ≠ 0 → y ∈ fastEndpointOrdinaryRoom S rv reta →
        g (h, y) = f i h⁻¹ y) ∧
    ∀ i h y, h ∈ Metric.ball (0 : ℂ) (c / ((d i : ℝ) + 1)) → h ≠ 0 → y ∈ fastEndpointOrdinaryRoom S rv reta →
      ‖f i h⁻¹ y‖ ≤ A i

end Hilbert16.MixedLayers
