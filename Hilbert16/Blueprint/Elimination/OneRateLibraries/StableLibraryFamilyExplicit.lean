import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateStableRetestableLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateStableNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `stable_library_family_explicit`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

/-- The stable libraries have an explicit input room: one positive function
of the stable room data times the state radius bounds it from below, before
any kernel, certificate or request.
Source: `07-regular.tex:41–45,205–219,305–332,398–416`. -/
theorem stable_library_family_explicit : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : StableSpec, ∃ N : StableFormalNormalization S, ∃ B : StableLibrarySize N,
      κ (stableRoomData S) * S.stateRadius ≤ B.inputRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C → Nonempty (EveryColumnPrimitiveLibrary (.stable S C)) := by
  obtain ⟨κN, hκN, hN⟩ := Packages.one_rate_stable_normalization
  obtain ⟨κL, hκL, hL⟩ := Packages.one_rate_stable_retestable_library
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
