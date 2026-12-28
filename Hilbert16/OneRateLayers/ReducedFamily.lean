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
import Hilbert16.OneRateLayers.ReducedSystem
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The reduced endpoint family of a layer passage

The imbalance normalization modulo the ideal of mixed charges above the budget,
truncated at a slow order, conjugates the passage to a balanced drift of
positive charge. Treating the layer exponential, the clock-weighted layer
exponential and the inverse clock as independent small variables gives a
holomorphic reduced endpoint family; on the actual values it describes the
passage up to the next charge and an exponentially small error.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The reduced endpoint family of the continued passage: imbalance
normalization modulo the ideal of mixed charges above the budget, optimal
truncation of the transform and the balanced drift with exponentially small
residual on a dummy inverse-clock disk, the mixed-monomial charge bound on the
polygon, inversion of the input transform, the positive-charge drift, and
comparison with the actual solution along the polygon.
Source: `07-regular.tex:184–303,305–397`. -/
theorem exists_layerReducedFamily {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} (Φ : LayerComplexPassage B) :
    Nonempty (LayerReducedFamily Φ) := by
  obtain ⟨Y⟩ := exists_layerReducedSystem Φ
  choose M hM using Y.exists_value_bound
  exact ⟨{ radius := Y.radius
           radius_positive := Y.radius_positive
           dummy := Y.dummy
           dummy_positive := Y.dummy_positive
           bound := M
           value := Y.value
           analytic := Y.value_analytic
           bounded := fun K J x w hx hw => hM K J x w hx hw
           order_consistent := fun K J J' hJ w hw => Y.order_consistent K hJ hw
           charge_consistent := fun K K' J hK w hw => Y.charge_consistent hK J hw
           comparison := Y.comparison }⟩

end Hilbert16.OneRateLayers
