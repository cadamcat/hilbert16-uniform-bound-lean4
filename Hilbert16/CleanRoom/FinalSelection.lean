import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ComparedReadings
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The final selection after completing all replacements

The inverse correction, when made, selects a sequence and
adjusts its anchors. It adds no structural step. Keep the
stability estimate on the final sequence for the comparisons
at every earlier occurrence.
Source: `05-elimination.tex:319–332,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {S : Segment E E Z}
  {hk : I.k = O.k} {ρ : ℕ → ℝ}

def finalSelection (R : LiftRequest X I L) (V : Segment X I E) (W : Segment X I Z)
    (O : Endpoint source) (ρ : ℕ → ℝ) (pw : ℕ) : Prop :=
  (W.changes = V.changes ∨ W.changes = V.changes ++ [.select, .adjust]) ∧
  R.orderedThrough W C.changes.length ∧
  ∃ hk : I.k = O.k,
    O.StableThrough Z (fun j => Fin.cast hk (W.retention.free j)) (W.hitScale ρ) pw

theorem finalSelection.self (ordered : R.orderedThrough V C.changes.length)
    (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw) :
    R.finalSelection V V O ρ pw :=
  ⟨Or.inl rfl, ordered, hk, stable⟩

theorem finalSelection.correct (ordered : R.orderedThrough V C.changes.length)
    (ch : S.changes = [.select, .adjust]) (hk : I.k = O.k)
    (stable : O.StableThrough Z (fun j => Fin.cast hk (V.retention.free j))
      ((V.extend S).hitScale ρ) pw) :
    R.finalSelection V (V.extend S) O ρ pw := by
  refine ⟨Or.inr ?_, ordered.append_empty S ?_, hk, stable⟩
  · rw [V.extend_changes, ch, Change.cast_select_adjust]
  · rw [Segment.shape, ch]
    rfl

theorem finalSelection.shape (sel : R.finalSelection V W O ρ pw) :
    W.changes.take V.changes.length = V.changes ∧ W.shape = V.shape := by
  rcases sel.1 with h | h
  · rw [Segment.shape, Segment.shape, h, List.take_length]
    exact ⟨rfl, rfl⟩
  · rw [Segment.shape, Segment.shape, h, List.take_left, List.filterMap_append]
    simp [Change.shape]

#print axioms finalSelection.self
#print axioms finalSelection.correct
#print axioms finalSelection.shape

end Hilbert16.CleanRoom.LiftRequest
