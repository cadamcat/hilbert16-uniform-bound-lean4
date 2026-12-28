import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChargeDescription
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.Dispersal
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.Library
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Descent
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.Pending.StableChargeDescriptionExists
import Hilbert16.OneRateLayers.Stable.Pending.StablePassageExists
import Hilbert16.OneRateLayers.StableLibrary
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.ConstructiveLayerPackets
import Hilbert16.RawPackets.ConstructiveStablePackets
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
/-! # One-rate libraries with retained concrete plan sources

The original packet selector, retest diagrams and every-column bounds are
chosen together with the original concrete dispersals and their restricted
plan traces on those same selected arrays.
Source: `07-regular.tex:82–183,334–429,433–679`;
`04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
  Hilbert16.LocalElimination

/-- The layer library retains its concrete plan sources with its original
packet selector, descent and every-column estimates.
Source: `07-regular.tex:82–183,334–429,433–679`; `04-calculus.tex:90–158`. -/
theorem exists_layer_library_with_forwardPlanSources_and_sourceRetention {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) :
    ∃ B : LayerLibrarySize N, ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S),
      B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.layer S C),
        PrimitiveLibraryForwardPlanSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨B, ⟨Φ⟩⟩ := exists_layerComplexPassage N
  obtain ⟨X⟩ := exists_layerChargeDescription Φ
  refine ⟨B, fun a K C hC => ?_⟩
  choose P hP hsafe hcut hrebase using fun m n k F b D A word =>
    exists_layerExtracted_packets_from_rooms_with_sourceRetention (m := m) (n := n) (k := k) (F := F) (b := b) (D := D)
      X C hC A word
  let L : EveryColumnPrimitiveLibrary (.layer S C) := {
    library :=
      { packet := P
        descent := fun m n k m' n' k' F F' b b' D D' A A' R word =>
          layerExtractedArray_descent X C hC R word _ _
            (hP m n k F b D A word) (hP m' n' k' F' b' D' A' word)
        chart_frame := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact (layer_forwardPlanSource X C hC A word).forwardCohort.cohortSource.chartFramed
        controlled_family_estimates := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_origin
            (.layer X C hC A word) }
    every_column := fun m n k F b D A word => hsafe m n k F b D A word }
  refine ⟨L, ?_, ?_⟩
  · intro m n k F b D A word
    change ChartFramedWithForwardPlanSource A word (P m n k F b D A word).core.tree.array
    rw [hP m n k F b D A word]
    exact layer_forwardPlanSource X C hC A word
  · intro m n k F b D A word
    exact ⟨hcut m n k F b D A word, hrebase m n k F b D A word⟩

/-- Project the concrete plans and source retention of the selected library. -/
theorem exists_layer_library_with_concretePlanSources_and_sourceRetention {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) :
    ∃ B : LayerLibrarySize N, ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S),
      B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.layer S C),
        PrimitiveLibraryConcretePlanSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨B, hB⟩ := exists_layer_library_with_forwardPlanSources_and_sourceRetention N
  refine ⟨B, fun a K C compatible => ?_⟩
  obtain ⟨L, forward, retained⟩ := hB a K C compatible
  exact ⟨L, forward.concretePlans, retained⟩

/-- Project the original chart provenance from the same source-retaining library. -/
theorem exists_layer_library_with_concretePlanSources {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) :
    ∃ B : LayerLibrarySize N, ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S),
      B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.layer S C),
        PrimitiveLibraryConcretePlanSources L.library := by
  obtain ⟨B, h⟩ := exists_layer_library_with_concretePlanSources_and_sourceRetention N
  refine ⟨B, fun a K C hC => ?_⟩
  obtain ⟨L, hsource, _⟩ := h a K C hC
  exact ⟨L, hsource⟩

/-- The stable library retains its concrete plan sources with its original
packet selector, descent and every-column estimates.
Source: `07-regular.tex:82–183,334–429,433–679`; `04-calculus.tex:90–158`. -/
theorem exists_stable_library_with_forwardPlanSources_and_sourceRetention  : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : StableSpec} (N : StableFormalNormalization S), ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * min S.stateRadius N.fiberRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.stable S C),
          PrimitiveLibraryForwardPlanSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨κ, hκ, hpass⟩ := exists_stableComplexPassage_explicit
  refine ⟨κ, hκ, fun {S} N => ?_⟩
  obtain ⟨B, hB, ⟨Φ⟩⟩ := hpass N
  obtain ⟨X⟩ := exists_stableChargeDescription Φ
  refine ⟨B, hB, fun a K C hC => ?_⟩
  choose P hP hsafe hcut hrebase using fun m n k F b D A word =>
    exists_stableExtracted_packets_from_rooms_with_sourceRetention (m := m) (n := n) (k := k) (F := F) (b := b) (D := D)
      X C hC A word
  let L : EveryColumnPrimitiveLibrary (.stable S C) := {
    library :=
      { packet := P
        descent := fun m n k m' n' k' F F' b b' D D' A A' R word =>
          stableExtractedArray_descent X C hC R word _ _
            (hP m n k F b D A word) (hP m' n' k' F' b' D' A' word)
        chart_frame := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact (stable_forwardPlanSource X C hC A word).forwardCohort.cohortSource.chartFramed
        controlled_family_estimates := fun m n k F b D A word => by
          rw [hP m n k F b D A word]
          exact Hilbert16.LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_origin
            (.stable X C hC A word) }
    every_column := fun m n k F b D A word => hsafe m n k F b D A word }
  refine ⟨L, ?_, ?_⟩
  · intro m n k F b D A word
    change ChartFramedWithForwardPlanSource A word (P m n k F b D A word).core.tree.array
    rw [hP m n k F b D A word]
    exact stable_forwardPlanSource X C hC A word
  · intro m n k F b D A word
    exact ⟨hcut m n k F b D A word, hrebase m n k F b D A word⟩

/-- Project the concrete plans and source retention of the selected library. -/
theorem exists_stable_library_with_concretePlanSources_and_sourceRetention  : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : StableSpec} (N : StableFormalNormalization S), ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * min S.stateRadius N.fiberRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.stable S C),
          PrimitiveLibraryConcretePlanSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨κ, hκ, h⟩ := exists_stable_library_with_forwardPlanSources_and_sourceRetention
  refine ⟨κ, hκ, fun {_} N => ?_⟩
  obtain ⟨B, bound, hB⟩ := h N
  refine ⟨B, bound, fun a K C compatible => ?_⟩
  obtain ⟨L, forward, retained⟩ := hB a K C compatible
  exact ⟨L, forward.concretePlans, retained⟩

/-- Project the original chart provenance from the same source-retaining library. -/
theorem exists_stable_library_with_concretePlanSources  : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : StableSpec} (N : StableFormalNormalization S), ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * min S.stateRadius N.fiberRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.stable S C),
          PrimitiveLibraryConcretePlanSources L.library := by
  obtain ⟨κ, hκ, h⟩ := exists_stable_library_with_concretePlanSources_and_sourceRetention
  refine ⟨κ, hκ, fun {S} N => ?_⟩
  obtain ⟨B, hB, hC⟩ := h N
  refine ⟨B, hB, fun a K C hcompat => ?_⟩
  obtain ⟨L, hsource, _⟩ := hC a K C hcompat
  exact ⟨L, hsource⟩

#print axioms exists_layer_library_with_forwardPlanSources_and_sourceRetention
#print axioms exists_stable_library_with_forwardPlanSources_and_sourceRetention

end Hilbert16.RawPackets
