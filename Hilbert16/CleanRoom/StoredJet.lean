import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.InitialStoreIndex
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The assigned monomial slot as an ambient jet

Read the instruction at the computed position of the reverse
polynomial. This gives the operand at every later occurrence,
including occurrences inside a block of equations.
Source: `05-elimination.tex:264–281,305–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r size depth t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ν : Fin size → Space J.m}

private theorem reverse_at_last {d l : ℕ} (same : l = n + 1)
    (w : Fin l) (hw : w.val = n) (a : Space m) (depth : ℕ) :
    Change.store ((PacketFormula.monomial a : PacketFormula d l m k).reverseTaylor w depth) =
      Change.store ((PacketFormula.monomial a : PacketFormula d (n + 1) m k).reverseTaylor
        (Fin.last n) depth) := by
  subst l
  rw [show w = Fin.last n from Fin.ext hw]

private theorem align_monomial {l : ℕ} (a : Space m) (h : m = k) (p : l = m) :
    HEq (a ∘ Fin.cast h.symm) (a ∘ Fin.cast p) := by
  subst k l
  rfl

theorem orderedThrough.jet (ordered : R.orderedThrough V t)
    (stored : R.storedReverse V.earlier depth ν) (hd : 0 < depth)
    (other : U.m = J.m) (i : Fin size) (nn : 0 ≤ exponentOfCoordinates J.m (ν i)) :
    fromJet J U V (.monomial (ν i ∘ Fin.cast other)) (I.d + (I.d + 1) + 1 + i.val) := by
  obtain ⟨_, _, baseDepth, extra, perm, rest, _, _, stores, order, _⟩ := ordered
  obtain ⟨same, w, hw, reads⟩ := stored
  have shape : V.changes = reverseBlock J.n (I.d + 1) I.m I.k baseDepth ++ extra ++
      .select :: (R.mode.withStored (I.d + 1 + extra.length) :: perm ++ [.select, .adjust] ++ rest) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using order
  have atSlot (a : Fin size) :
      (V.changes.flatMap Change.instructions)[I.d + 1 + a.val]? =
        some (.absorb ((PacketFormula.monomial (ν a ∘ Fin.cast same.symm) :
          PacketFormula (I.d + (I.d + 1) + 1 + a.val) I.n I.m I.k).reverseTaylor w depth)) := by
    have read := reads.2.2 a
    rw [← V.expands, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at read
    exact read
  obtain ⟨zero, change⟩ := reverse_store_index baseDepth extra _ (fun c h => (stores c h).isStore) size V.changes shape
    (fun s hs => ⟨_, _, _, atSlot ⟨s, hs⟩⟩) i.isLt _ (atSlot i)
  rw [reverse_at_last R.augmented.1 w hw] at change
  refine ⟨trivial, I.d + 1 + i.val, depth, .monomial (ν i ∘ Fin.cast same.symm), hd,
    ?_, change, ⟨.monomial ?_ (align_monomial (ν i) same other)⟩, trivial⟩
  · rw [Segment.structuralIndex, zero]
    rfl
  · exact exponent_nonnegative_cast other.symm (ν i) nn

#print axioms orderedThrough.jet

end Hilbert16.CleanRoom.LiftRequest
