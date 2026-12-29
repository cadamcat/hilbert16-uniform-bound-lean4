import Hilbert16.OneRateLayers.ChargeDescription
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.Dispersal
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateLayerRetestableLibraryStatement
/-!
# One-rate layer primitive libraries

Fixed numerical rooms precede every certificate and request. On them the
actual layer passage continues holomorphically and has flag-independent
charge coefficients. Each flag substitution receives a packet realizing the
flag extraction of these coefficients, with safe columns in every controlled
response, and retests transport the extracted arrays by finite Taylor
extraction.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers in
/-- The actual one-rate layer packets with coefficient descent and safety of
every admissible column. Source: `07-regular.tex:82–136,148–183,334–429,433–679`. -/
theorem one_rate_layer_retestable_library_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.one_rate_layer_retestable_library_wiredStatement := by
  intro S R N
  obtain ⟨B, ⟨Φ⟩⟩ := exists_layerComplexPassage N
  obtain ⟨X⟩ := exists_layerChargeDescription Φ
  refine ⟨B, fun a K C hC => ?_⟩
  choose P hP hsafe using fun m n k F b D A word =>
    exists_layerExtracted_packets (m := m) (n := n) (k := k) (F := F) (b := b) (D := D)
      X C hC A word
  exact ⟨{
    library :=
      { packet := P
        descent := fun m n k m' n' k' F F' b b' D D' A A' R word =>
          layerExtractedArray_descent X C hC R word _ _
            (hP m n k F b D A word) (hP m' n' k' F' b' D' A' word)
        chart_frame := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact (layerChartDispersal X C hC A word (layer_chartColumnStructure X C hC A word)).chartFramed
        controlled_family_estimates := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_origin
            (.layer X C hC A word) }
    every_column := fun m n k F b D A word => hsafe m n k F b D A word }⟩

end Hilbert16.Blueprint.Packages
