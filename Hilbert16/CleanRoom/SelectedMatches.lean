import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRange
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.IntervalUses
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OperandPositions
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The operand comparisons at the corrected endpoint

Read the occurrences on the selected final history.
Its extension of the earlier list preserves the order
of calls and includes all old stores and solves.
Source: `05-elimination.tex:264–281,319–332,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order accuracy offset : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {slot : ℕ → ℕ}

theorem Segment.prefix_sublist (V : Segment X I E) {t : ℕ} (ht : t ≤ V.changes.length) (a : ℕ) :
    (V.prefixInterval t a).Sublist (V.interval a) := by
  suffices ∀ s ≥ t, (V.prefixInterval t a).Sublist (V.prefixInterval s a) from this _ ht
  intro s le
  induction le with
  | refl => exact .refl _
  | step _ ih =>
    rw [V.prefixInterval_succ]
    exact ih.trans (List.sublist_append_left _ _)

namespace LiftRequest

def finalSelection.Arguments (_ : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (_ : I.Earlier O) (_ : E.Earlier Z)
    (_ : R.matchesThrough V O slot pw order accuracy offset C.changes.length)
    (_ : R.testsThrough V O pw order accuracy offset C.changes.length)
    (_ : StrictMono slot) (_ : ∀ l ≤ J.d, slot l = I.d + 1 + l) : Prop :=
  R.argumentComparisons W R.ambientReferenceTransverse (fun _ => pw) order accuracy

theorem finalSelection.arguments_of_rooms (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (rooms : W.SiteRooms)
    (init : I.Earlier O) (tail : E.Earlier Z)
    (matched : R.matchesThrough V O slot pw order accuracy offset C.changes.length)
    (tests : R.testsThrough V O pw order accuracy offset C.changes.length)
    (mono : StrictMono slot) (initial : ∀ l ≤ J.d, slot l = I.d + 1 + l) :
    finalSelection.Arguments sel init tail matched tests mono initial := by
  obtain ⟨sub, same⟩ := sel.shape
  obtain ⟨_, ordered, hk, stable⟩ := sel
  have through (U : Endpoint source) (start : O.Earlier U) (last : U.Earlier E) :
      R.continuation W U pw := ⟨⟨_, ordered⟩, last.trans tail, O, hk, init, start, stable⟩
  have size := matched.1
  rw [C.structuralIndex_last] at size
  have le : V.changes.length ≤ W.changes.length := by
    have length := congrArg List.length sub
    rw [List.length_take] at length
    omega
  have all : R.intervalMatch W slot pw order accuracy := by
    intro i hi
    rw [same, size, Nat.add_sub_cancel]
    obtain ⟨xs, subset, pairs⟩ :=
      (matched.2 W tail sub through slot (fun _ _ => rfl) i).1
    exact ⟨xs, subset.trans (W.prefix_sublist le _), pairs⟩
  have tested := tests W tail sub through
  refine ⟨all.operands mono initial, all.calls_of_rooms rooms, ?_, all.divisors, ?_⟩
  · intro i hi c hc _ γ unit factor
    have active : c.shape.isSome := by
      have typed := factor.2
      cases c <;> first | rfl | exact False.elim typed
    obtain ⟨j, hj, eq, d, hd, _, width, _⟩ := tested i hi c hc active
    exact ⟨j, hj, by rw [same]; omega, d, hd, width γ unit factor⟩
  · intro i hi c hc active l q d b v idx solve
    obtain ⟨j, hj, eq, target, step, structure', _, _, equation⟩ := tested i hi c hc active
    exact ⟨j, hj, by rw [same]; omega, ⟨target, step, structure'⟩, equation l q d b v idx solve⟩

theorem finalSelection.equations (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (init : I.Earlier O) (tail : E.Earlier Z)
    (matched : R.matchesThrough V O slot pw order accuracy offset C.changes.length)
    (tests : R.testsThrough V O pw order accuracy offset C.changes.length)
    (thick : R.mode.fresh = 1) (a : ℕ) :
    W.equations (W.shape.length - C.shape.length + a) =
      (C.equations a).map (GermTuple.front R.mode.baseValue) := by
  obtain ⟨sub, same⟩ := sel.shape
  obtain ⟨_, ordered, hk, stable⟩ := sel
  have through (U : Endpoint source) (start : O.Earlier U) (last : U.Earlier E) :
      R.continuation W U pw := ⟨⟨_, ordered⟩, last.trans tail, O, hk, init, start, stable⟩
  have size := matched.1
  rw [C.structuralIndex_last] at size
  have count := (congrArg List.length same).trans size
  rw [count, Nat.add_sub_cancel]
  apply Segment.equations_after count
  intro i hi c hc active
  obtain ⟨j, _, eq, _, _, _, _, comp, _⟩ := tests W tail sub through i hi c hc active
  rw [← eq]
  exact comp thick active

#print axioms finalSelection.equations
#print axioms finalSelection.arguments_of_rooms

end LiftRequest
#print axioms Segment.prefix_sublist
end Hilbert16.CleanRoom
