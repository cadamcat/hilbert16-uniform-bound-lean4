import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerRectificationStatement
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FlowExtension
import Hilbert16.OneRateLayers.Pending.RectifiedField
/-!
# Rectification of one-rate layer fields

The actual regular base flow is extended to a common complex room, and the
original layer field is divided by its state derivative.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Extend the actual regular base flow to a common complex room and rectify
the original layer field there. Source: `07-regular.tex:68–81`. -/
theorem one_rate_layer_rectification_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.one_rate_layer_rectification_wiredStatement := by
  intro S
  obtain ⟨E⟩ := Hilbert16.OneRateLayers.exists_layerFlowExtension S
  exact E.nonempty_rectification

#print axioms Hilbert16.Blueprint.Packages.one_rate_layer_rectification_proof

end Hilbert16.Blueprint.Packages
