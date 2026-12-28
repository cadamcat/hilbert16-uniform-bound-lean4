import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseBlock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The chronological positions of the opening and the correction

Only the reverse polynomials and the additional stored operands
increase the index of the transverse equation. The selections and
adjustments at the placed and corrected points add no structural
change to the replayed list.
Source: `05-elimination.tex:48–58,254–269,319–332,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E}

theorem chronological_of_opening {depth cnt : ℕ} (pos : 0 < depth)
    (retain : V.retention = R.retention) (clock : V.clock = R.clock)
    {extra perm rest : List (Change I.m I.k)} (reorder : R.mode.reorder perm)
    (len : extra.length = cnt)
    (stores : ∀ c ∈ extra, ∃ (d l : ℕ) (f : PacketFormula d l I.m I.k), c = .store f)
    (changes : V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [Change.select] ++
        R.mode.withStored (I.d + 1 + cnt) :: perm ++ [.select, .adjust] ++ rest)
    (lifted : List.Forall₂ Shape.lifted C.shape (rest.filterMap Change.shape)) :
    R.Chronological V := by
  let stored : Change I.m I.k → Bool := fun c => match c with
    | .store _ => true
    | _ => false
  let block := reverseBlock J.n (I.d + 1) I.m I.k depth
  have every : block.filter stored = block := by
    refine List.filter_eq_self.mpr fun c hc => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    rfl
  have more : extra.filter stored = extra := by
    refine List.filter_eq_self.mpr fun c hc => ?_
    obtain ⟨_, _, _, rfl⟩ := stores c hc
    rfl
  have size : ((block ++ (extra ++ [Change.select])).filter stored).length = I.d + 1 + cnt := by
    rw [List.filter_append, List.filter_append, every, more,
      show [Change.select].filter stored = [] from rfl, List.append_nil, List.length_append, len]
    simp [block, reverseBlock]
  refine ⟨retain, clock, depth, extra ++ [Change.select], perm, [Change.select, Change.adjust] ++ rest, pos,
    ?_, ?_, reorder, ?_⟩
  · have assemble (test : Change I.m I.k → Bool) (agree : ∀ c, test c = stored c) :
        V.changes = block ++ (extra ++ [Change.select]) ++
          R.mode.withStored ((block ++ (extra ++ [Change.select])).filter test).length ::
            (perm ++ ([Change.select, Change.adjust] ++ rest)) := by
      rw [funext agree, size, changes]
      simp only [block, List.append_assoc, List.cons_append, List.nil_append]
    apply assemble
    intro c
    cases c <;> rfl
  · intro c hc
    rcases List.mem_append.mp hc with he | hs
    · obtain ⟨_, _, _, rfl⟩ := stores c he
      trivial
    · obtain rfl := List.mem_singleton.mp hs
      trivial
  · exact lifted

theorem Chronological.select (chron : R.Chronological V) {S : Segment E E Z}
    (steps : S.changes = [.select, .adjust]) : R.Chronological (V.extend S) := by
  obtain ⟨retain, clock, depth, extra, perm, rest, pos, changes, stores, reorder, lifted⟩ := chron
  refine ⟨retain, clock, depth, extra, perm, rest ++ [.select, .adjust], pos,
    ?_, stores, reorder, ?_⟩
  · rw [Segment.extend_changes, steps, Change.cast_select_adjust, changes]
    simp only [List.append_assoc, List.cons_append]
  · simpa only [List.filterMap_append, show ([.select, .adjust] : List (Change I.m I.k)).filterMap
      Change.shape = [] from rfl, List.append_nil] using lifted

#print axioms chronological_of_opening
#print axioms Chronological.select

end Hilbert16.CleanRoom.LiftRequest
