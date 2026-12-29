import Hilbert16.TerminalAtlas.PrimaryClock.Pending.CompatibleRoom
import Hilbert16.OneRateStable.Package
import Hilbert16.RawPackets.OneRateLibraryConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
/-! # Stable libraries with the original concrete plan retained

The same early input fraction precedes every stable specification. Each
compatible kernel keeps the concrete dispersal of its selected arrays.
Source: 07-regular.tex:41–45,205–219,305–332,398–416;
10-terminal.tex:973–1029; 04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The explicit stable fraction retains concrete plan sources on each
selected library, before any residual field or cut is chosen.
Source: 07-regular.tex:41–45,205–219,305–332; 04-calculus.tex:95–158. -/
theorem stable_library_family_explicit_with_forwardPlanSources :
    ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
      ∀ S : StableSpec, ∃ N : StableFormalNormalization S, ∃ B : StableLibrarySize N,
        κ (stableRoomData S) * S.stateRadius ≤ B.inputRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
          B.Compatible C → ∃ L : EveryColumnPrimitiveLibrary (.stable S C),
            PrimitiveLibraryForwardPlanSources L.library := by
  obtain ⟨κN, hκN, hN⟩ := Packages.one_rate_stable_normalization_proof
  obtain ⟨κL, hκL, hL⟩ := exists_stable_library_with_forwardPlanSources_and_sourceRetention
  refine ⟨fun D => κL D * min 1 (κN D), fun D => mul_pos (hκL D) (lt_min one_pos (hκN D)),
    fun S => ?_⟩
  obtain ⟨N, hNf⟩ := hN S
  obtain ⟨B, hBi, hB⟩ := hL N
  refine ⟨N, B, ?_, fun a K C compat => by
    obtain ⟨L, forward, _⟩ := hB a K C compat
    exact ⟨L, forward⟩⟩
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

/-- The residual field's numerical room and its selected library keep the
concrete plan. The cohort record is the same library, projected afterwards.
Source: 07-regular.tex:41–45,305–332; 04-calculus.tex:95–158. -/
theorem stable_residual_source_with_forwardPlanSources
    {S : StableSpec} {η : Space S.ordinaryDimension} (b : StableResidualField S η) :
    ∃ Q : StableResidualSource b, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨_, _, hfamily⟩ := stable_library_family_explicit_with_forwardPlanSources
  obtain ⟨N, B, _, hlib⟩ := hfamily b.spec
  let M := Classical.choice (Hilbert16.TerminalAtlas.PrimaryClock.compatibleRoom_exists B)
  obtain ⟨L, hL⟩ := hlib _ M.room.kernel M.room.certificate M.compatible
  exact ⟨⟨M.room, L.library, hL.forwardCohorts.cohortSources⟩, hL⟩

end Hilbert16.RawPackets
