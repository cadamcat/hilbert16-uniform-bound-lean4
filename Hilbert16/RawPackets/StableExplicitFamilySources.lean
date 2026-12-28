import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Package
import Hilbert16.RawPackets.OneRateLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
/-! # Explicit stable library families with retained chart sources

One positive input fraction is chosen before each stable specification,
normalization and numerical cap. Compatible kernels retain chart sources
on the same library packet arrays.
Source: `07-regular.tex:41–45,205–219,305–332,398–416`;
`10-terminal.tex:973–1029,1135–1154`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A fraction depending only on the stable room data precedes all
specifications and compatible certificates. Each selected every-column
library retains its actual chart response sources.
Source: `07-regular.tex:41–45,205–219,305–332,398–416`;
`10-terminal.tex:973–1029,1135–1154`. -/
theorem stable_library_family_explicit_with_chartCohortSources_and_sourceRetention : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : StableSpec, ∃ N : StableFormalNormalization S, ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * S.stateRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.stable S C),
        PrimitiveLibraryChartCohortSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨κN, hκN, hN⟩ := Packages.one_rate_stable_normalization_proof
  obtain ⟨κL, hκL, hL⟩ := exists_stable_library_with_chartCohortSources_and_sourceRetention
  refine ⟨fun D => κL D * min 1 (κN D), fun D => mul_pos (hκL D) (lt_min one_pos (hκN D)),
    fun S => ?_⟩
  obtain ⟨N, hNf⟩ := hN S
  obtain ⟨B, hBi, hB⟩ := hL N
  refine ⟨N, B, ?_, hB⟩
  have hs := S.stateRadius_positive
  have hk := (hκL (stableRoomData S)).le
  have hmin : min 1 (κN (stableRoomData S)) * S.stateRadius ≤ min S.stateRadius N.fiberRadius :=
    le_min (by nlinarith [min_le_left 1 (κN (stableRoomData S))])
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans hNf)
  calc κL (stableRoomData S) * min 1 (κN (stableRoomData S)) * S.stateRadius
      = κL (stableRoomData S) * (min 1 (κN (stableRoomData S)) * S.stateRadius) := by ring
    _ ≤ κL (stableRoomData S) * min S.stateRadius N.fiberRadius :=
        mul_le_mul_of_nonneg_left hmin hk
    _ ≤ B.inputRadius := hBi

/-- Project the original room bounds and chart sources from the same retained libraries. -/
theorem stable_library_family_explicit_with_chartCohortSources : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : StableSpec, ∃ N : StableFormalNormalization S, ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * S.stateRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.stable S C),
        PrimitiveLibraryChartCohortSources L.library := by
  obtain ⟨κ, hκ, h⟩ := stable_library_family_explicit_with_chartCohortSources_and_sourceRetention
  refine ⟨κ, hκ, fun S => ?_⟩
  obtain ⟨N, B, hB, hlib⟩ := h S
  refine ⟨N, B, hB, fun a K C hC => ?_⟩
  obtain ⟨L, hsource, _⟩ := hlib a K C hC
  exact ⟨L, hsource⟩

end Hilbert16.RawPackets
