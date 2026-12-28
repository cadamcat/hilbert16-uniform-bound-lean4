import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.Comparison
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ReducedValueAnalytic
import Hilbert16.OneRateLayers.Pending.ReducedValueBound
import Hilbert16.OneRateLayers.ReducedConstruction
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The reduced system of a layer passage: consistency
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/-- Raising the slow order changes the reduced output by the order of the
first omitted inverse-clock power. Source: `07-regular.tex:290–303,334–339`. -/
theorem LayerReducedSystem.order_consistent (Y : LayerReducedSystem Φ) (K : ℕ) {J J' : ℕ}
    (hJ : J ≤ J') {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C : ℝ, ∀ x ∈ reducedPolydisc (Y.radius K) (Y.dummy K) J',
      ‖Y.value K J x w - Y.value K J' x w‖ ≤ C * ‖x.2.2‖ ^ J :=
  Y.value_order_consistent K J J' hJ w hw

/-- Raising the charge budget changes the reduced output by the next charge.
Source: `07-regular.tex:334–339,398–416`. -/
theorem LayerReducedSystem.charge_consistent (Y : LayerReducedSystem Φ) {K K' : ℕ} (hK : K ≤ K')
    (J : ℕ) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : ℂ × ℂ × ℂ, ‖x.1‖ < ε → ‖x.2.1‖ < ε → ‖x.2.2‖ < ε →
      ‖Y.value K J x w - Y.value K' J x w‖ ≤ C * (max ‖x.1‖ ‖x.2.1‖) ^ (K + 1) :=
  Y.value_charge_consistent K K' J hK w hw

end Hilbert16.OneRateLayers
