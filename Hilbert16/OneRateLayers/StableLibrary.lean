import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Descent
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedPackets
import Hilbert16.OneRateLayers.Stable.Pending.StableChargeDescriptionExists
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.OneRateLayers.Stable.Pending.StablePassageExists
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateStableRetestableLibraryStatement
/-!
# Stable one-rate primitive libraries

One numerical room, with an explicit input fraction of the state and fiber
rooms, precedes every certificate and request. On it the actual stable passage
continues holomorphically and has flag-independent charge coefficients with no
outside clock power. Each flag substitution receives a packet realizing the flag
extraction of these coefficients, with safe columns in every controlled response,
and retests transport the extracted arrays by finite Taylor extraction.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers in
/-- The actual stable packets with coefficient descent and safety of every
admissible column. Source: `07-regular.tex:138–183,334–350,398–429,433–679`. -/
theorem one_rate_stable_retestable_library_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.one_rate_stable_retestable_library_wiredStatement := by
  obtain ⟨κ, hκ, hpass⟩ := exists_stableComplexPassage_explicit
  refine ⟨κ, hκ, fun {S} N => ?_⟩
  obtain ⟨B, hB, ⟨Φ⟩⟩ := hpass N
  obtain ⟨X⟩ := exists_stableChargeDescription Φ
  refine ⟨B, hB, fun a K C hC => ?_⟩
  choose P hP hsafe using fun m n k F b D A word =>
    exists_stableExtracted_packets (m := m) (n := n) (k := k) (F := F) (b := b) (D := D)
      X C hC A word
  exact ⟨{
    library :=
      { packet := P
        descent := fun m n k m' n' k' F F' b b' D D' A A' R word =>
          stableExtractedArray_descent X C hC R word _ _
            (hP m n k F b D A word) (hP m' n' k' F' b' D' A' word)
        chart_frame := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact (stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)).chartFramed
        controlled_family_estimates := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_origin
            (.stable X C hC A word) }
    every_column := fun m n k F b D A word => hsafe m n k F b D A word }⟩

end Hilbert16.Blueprint.Packages
