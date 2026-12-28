import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StructuralList
/-! # Scalar stores and unchanged structural indices

A store changes the list of available slots while leaving all
structural positions in place. The earlier comparisons persist
at the same indices through the extension of the lifted history.
Source: `05-elimination.tex:48–58,254–269,319–332,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {S : Segment E E Z}
  {t : ℕ} {c : Change J.m J.k}

theorem Change.filterMap_cast_empty {m k m' k' : ℕ} {cs : List (Change m k)}
    (hm : m = m') (hk : k = k') (empty : cs.filterMap Change.shape = []) :
    (cs.map (Change.cast hm hk)).filterMap Change.shape = [] := by
  subst hm
  subst hk
  rw [show Change.cast (rfl : m = m) (rfl : k = k) = id from funext fun _ => rfl, List.map_id]
  exact empty

theorem Segment.extend_shape_empty (V : Segment X I E) (empty : S.shape = []) :
    (V.extend S).shape = V.shape := by
  rw [shape, V.extend_changes, List.filterMap_append,
    Change.filterMap_cast_empty _ _ empty, List.append_nil]
  rfl

namespace LiftRequest

theorem pairedThrough.append_empty (prev : R.pairedThrough V O ρ pw order accuracy t)
    (empty : S.shape = []) : R.pairedThrough (V.extend S) O ρ pw order accuracy t := by
  intro i hi letter hc active
  obtain ⟨j, hj, offset, matched⟩ := prev i hi letter hc active
  obtain ⟨lt, index, _⟩ := Segment.selected_position hj S
  refine ⟨j, lt, ?_, matched.extend hj S⟩
  rw [index, Segment.extend_shape_empty (S := S) V empty]
  exact offset

theorem orderedThrough.advance_empty (prev : R.orderedThrough V t)
    (hc : C.changes[t]? = some c) (inactive : c.shape = none) (empty : S.shape = []) :
    R.orderedThrough (V.extend S) (t + 1) := by
  refine prev.append hc S ?_ ?_ <;> rw [inactive, Change.filterMap_cast_empty _ _ empty]
  · exact .nil
  · exact fun _ => .nil

theorem pairedThrough.advance_empty (prev : R.pairedThrough V O ρ pw order accuracy t)
    (hc : C.changes[t]? = some c) (inactive : c.shape = none) (empty : S.shape = []) :
    R.pairedThrough (V.extend S) O ρ pw order accuracy (t + 1) :=
  (prev.skip hc inactive).append_empty empty

end LiftRequest

#print axioms Segment.extend_shape_empty
#print axioms LiftRequest.pairedThrough.append_empty
#print axioms LiftRequest.orderedThrough.advance_empty
#print axioms LiftRequest.pairedThrough.advance_empty

end Hilbert16.CleanRoom
