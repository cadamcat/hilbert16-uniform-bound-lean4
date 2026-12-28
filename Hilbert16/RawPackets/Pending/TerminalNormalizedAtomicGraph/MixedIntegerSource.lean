import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.RoomAdmissionChartCohortSources
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Canonical one-rate sources for the integer mixed gauge field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

structure MixedIntegerSource {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) where
  room : LayerRoom (R.integerSpec N)
  positive : 0 < room.thr
  large : 1 < room.thr
  library : RetestablePrimitiveLibrary (.layer (R.integerSpec N) (room.certificate positive))
  sources : PrimitiveLibraryChartCohortSources library

/-- The actual endpoint-centered mixed gauge field constructs one room
and its SAME source-backed library before a fixed cut is chosen.
Source: 07-regular.tex:68–81,334–679; 10-terminal.tex:973–1029. -/
theorem mixed_integer_source_exists {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) : Nonempty (MixedIntegerSource R N) := by
  let T := R.integerSpec N
  obtain ⟨θ,a,i,p,hθ,ha,hi,hp,hlib⟩ := layer_room_library_with_chartCohortSources T
  obtain ⟨M,hMt,hMa,hMi,hMp⟩ := LayerRoom.exists_le T (R.integerSpec_base_zero N) θ a
    (min i (T.base.stateRadius/2)) (min p (T.base.parameterRadius/2))
    (by linarith) ha (lt_min hi (half_pos T.base.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self T.base.stateRadius_positive))
    (lt_min hp (half_pos T.base.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self T.base.parameterRadius_positive))
  have hM : 0 < M.thr := by rw [hMt]; linarith
  obtain ⟨L,hL⟩ := hlib M hM (by rw [hMt]) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)
  exact ⟨⟨M,hM,by rw [hMt]; exact hθ,L,hL⟩⟩

def MixedIntegerSource.primitive {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
    {N : MixedChargeNormalization S} (Q : MixedIntegerSource R N) :
    AdmittedPrimitive (1+((R.integerSpec N).left.count+
      ((R.integerSpec N).right.count+(1+(R.integerSpec N).ordinaryDimension)))) :=
  Q.room.admitted Q.positive Q.library

theorem MixedIntegerSource.primitive_sources {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
    {N : MixedChargeNormalization S} (Q : MixedIntegerSource R N) :
    PrimitiveLibraryChartCohortSources Q.primitive.library := Q.sources

end Hilbert16.RawPackets
