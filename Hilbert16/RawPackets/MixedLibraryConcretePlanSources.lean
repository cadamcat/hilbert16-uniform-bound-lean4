import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.TerminalDescent
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.MixedCanonicalConcretePlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # Mixed libraries with retained concrete plan sources

The original regime recipes and packet selector retain concrete plan sources
on the selected arrays through their coefficient descent diagrams.
Source: `08-mixed.tex:209–1423,1491–1570`; `04-calculus.tex:245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers

/-- The canonical recipes supply the original library and its descent, with
concrete plan sources on the arrays of the same selected packets.
Source: `08-mixed.tex:1138–1423,1491–1570`. -/
theorem mixed_library_of_canonical_concretePlanSources
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hP : MixedCanonicalConcretePlanSources C) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨ρ, hρ⟩ := hP
  choose hadm hF hsource P hP using hρ
  let L : RetestablePrimitiveLibrary (.mixed S C) := {
           packet := P
           descent := fun m n k m' n' k' F F' b b' D D' A A' R word =>
             mixed_terminal_descent (ρ word) R word _ _
               (hadm m n k F b D A word) (hadm m' n' k' F' b' D' A' word)
               (hP m n k F b D A word) (hP m' n' k' F' b' D' A' word)
           chart_frame := fun m n k F b D A word => by
             rw [hP m n k F b D A word]
             exact hF m n k F b D A word
           controlled_family_estimates := fun m n k F b D A word => by
             rw [hP m n k F b D A word]
             exact LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan
               (hsource m n k F b D A word) }
  refine ⟨L, ?_⟩
  intro m n k F b D A word
  change ChartFramedWithConcretePlanSource A word (P m n k F b D A word).core.tree.array
  rw [hP m n k F b D A word]
  exact hsource m n k F b D A word

/-- The undamped library retains concrete plan sources with the
original size chosen before every compatible certificate.
Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem mixed_undamped_retestable_library_with_concretePlanSources
    {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) :
    ∃ B : MixedTreeLibrarySize G, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C →
        ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨B, hB⟩ := exists_mixed_undamped_canonical_packets_with_concretePlanSource h G Q
  exact ⟨B, fun a K C hC => mixed_library_of_canonical_concretePlanSources C (hB a K C hC)⟩

/-- The damped library retains concrete plan sources on all three
regimes, preserving the original uniform fraction and all three size bounds.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem mixed_damped_retestable_library_with_concretePlanSources :
    ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
      ∀ {S : MixedSpec} (_ : S.damped = true) (G : MixedTreeCoefficients S)
        (_ : MixedClusterCalculus) (Φ : MixedFastChartLibrary S),
      ∃ B : MixedDampedLibrarySize G Φ,
        κ (mixedRoomData S) * min G.amplitude Φ.amplitude ≤ B.amplitude ∧
        κ (mixedRoomData S) * min G.inputRadius Φ.stateRadius ≤ B.inputRadius ∧
        κ (mixedRoomData S) * min G.parameterRadius Φ.parameterRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S), B.Compatible C →
          ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨κ, hκ, hP⟩ := exists_mixed_damped_canonical_packets_with_concretePlanSource
  refine ⟨κ, hκ, fun h G Q Φ => ?_⟩
  obtain ⟨B, hBa, hBi, hBp, hB⟩ := hP h G Q Φ
  exact ⟨B, hBa, hBi, hBp,
    fun a K C hC => mixed_library_of_canonical_concretePlanSources C (hB a K C hC)⟩

end Hilbert16.RawPackets
