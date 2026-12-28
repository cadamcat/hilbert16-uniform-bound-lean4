import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.RoomAdmissionChartCohortSources
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # A source-backed canonical kernel for the rectified layer field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli

variable {S : LayerSpec} {η : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}

/-- The numerical room and sources belong to the same selected library. -/
structure LayerRectifiedSource (R : LayerRectifiedFieldRoom S η W V) where
  room : LayerRoom R.spec
  positive : 0 < room.thr
  large : 1 < room.thr
  library : RetestablePrimitiveLibrary (.layer R.spec (room.certificate positive))
  sources : PrimitiveLibraryChartCohortSources library

/-- The bounded rectified field constructs its own numerical room, actual
one-rate kernel and canonical source library before any fixed endpoint cut.
Source: 07-regular.tex:68–81,334–679; 10-terminal.tex:973–1029. -/
theorem layer_rectified_source_exists (R : LayerRectifiedFieldRoom S η W V) :
    Nonempty (LayerRectifiedSource R) := by
  obtain ⟨θ, a, i, p, hθ, ha, hi, hp, hlib⟩ := layer_room_library_with_chartCohortSources R.spec
  obtain ⟨M, hMt, hMa, hMi, hMp⟩ := LayerRoom.exists_le R.spec R.spec_base_zero θ a
    (min i (R.spec.base.stateRadius / 2)) (min p (R.spec.base.parameterRadius / 2))
    (by linarith) ha (lt_min hi (half_pos R.spec.base.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self R.spec.base.stateRadius_positive))
    (lt_min hp (half_pos R.spec.base.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self R.spec.base.parameterRadius_positive))
  have hM : 0 < M.thr := by rw [hMt]; linarith
  obtain ⟨L, hL⟩ := hlib M hM (by rw [hMt]) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)
  exact ⟨⟨M, hM, by rw [hMt]; exact hθ, L, hL⟩⟩

def LayerRectifiedSource.primitive {R : LayerRectifiedFieldRoom S η W V} (Q : LayerRectifiedSource R) :
    AdmittedPrimitive (1 + (R.spec.left.count + (R.spec.right.count + (1 + R.spec.ordinaryDimension)))) :=
  Q.room.admitted Q.positive Q.library

theorem LayerRectifiedSource.primitive_sources {R : LayerRectifiedFieldRoom S η W V}
    (Q : LayerRectifiedSource R) : PrimitiveLibraryChartCohortSources Q.primitive.library :=
  Q.sources

end Hilbert16.RawPackets
