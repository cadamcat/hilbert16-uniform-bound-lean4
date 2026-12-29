import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.RawPackets.LayerRoomConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
/-! # Rectified layer sources with the concrete plan retained

The numerical room is chosen from the same early bounds as the cohort
source. The selected library keeps its concrete dispersal; the cohort
record is only the projection of that library.
Source: 07-regular.tex:68–183,334–679; 04-calculus.tex:95–158;
10-terminal.tex:973–1029.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli

variable {S : LayerSpec} {η : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}

theorem layer_rectified_source_with_forwardPlanSources (R : LayerRectifiedFieldRoom S η W V) :
    ∃ Q : LayerRectifiedSource R, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨θ, a, i, p, hθ, ha, hi, hp, hlib⟩ := layer_room_library_with_forwardPlanSources_and_sourceRetention R.spec
  obtain ⟨M, hMt, hMa, hMi, hMp⟩ := LayerRoom.exists_le R.spec R.spec_base_zero θ a
    (min i (R.spec.base.stateRadius / 2)) (min p (R.spec.base.parameterRadius / 2))
    (by linarith) ha (lt_min hi (half_pos R.spec.base.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self R.spec.base.stateRadius_positive))
    (lt_min hp (half_pos R.spec.base.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self R.spec.base.parameterRadius_positive))
  have hM : 0 < M.thr := by rw [hMt]; linarith
  obtain ⟨L, hL, _⟩ := hlib M hM (by rw [hMt]) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)
  exact ⟨⟨M, hM, by rw [hMt]; exact hθ, L, hL.forwardCohorts.cohortSources⟩, hL⟩

end Hilbert16.RawPackets
