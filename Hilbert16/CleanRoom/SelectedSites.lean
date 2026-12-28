import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparisonOpening
import Hilbert16.CleanRoom.CorrespondingSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedMatches
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
/-! # The recorded analytic tuples after the final adjustment

A final subsequence and an adjustment add no scalar operation.
The ordinary germ comparison at each previous store applies
with the actual last clock. The resulting argument lists use
only the common center data and the new transverse base.
Source: `05-elimination.tex:319–332,383–435,474–493,660–668`. -/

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

theorem Segment.prefix_sites_succ {j : ℕ} {c : Change I.m I.k}
    (read : W.changes[j]? = some c) (none : ∀ i ∈ c.instructions, i.writesSlot = Option.none)
    (a : ℕ) :
    (W.prefixInterval (j + 1) a).flatMap Position.sites =
      (W.prefixInterval j a).flatMap Position.sites := by
  have empty : (W.inside j).flatMap Position.sites = [] := by
    apply Position.no_writes
    intro q hq
    apply none
    rw [← W.inside_instructions read]
    exact List.mem_map_of_mem hq
  rw [W.prefixInterval_succ, List.flatMap_append]
  split <;> simp only [empty, List.flatMap_nil, List.append_nil]

namespace LiftRequest

theorem finalSelection.sites (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (a : ℕ) : W.sites a = (W.prefixInterval V.changes.length a).flatMap Position.sites := by
  rw [Segment.sites, ← W.prefixInterval_full]
  rcases sel.1 with h | h
  · rw [h]
  · have first : W.changes[V.changes.length]? = some .select := by
      rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have last : W.changes[V.changes.length + 1]? = some .adjust := by
      rw [h, List.getElem?_append_right (Nat.le_succ _),
        show V.changes.length.succ - V.changes.length = 1 by omega]
      rfl
    have length : W.changes.length = V.changes.length + 1 + 1 := by
      rw [h, List.length_append]
      rfl
    rw [length, Segment.prefix_sites_succ last (by simp [Change.instructions, Instruction.writesSlot]),
      Segment.prefix_sites_succ first (by simp [Change.instructions, Instruction.writesSlot])]

def replayArguments (u : ℝ) (fixed : PrefixData J) (i : ℕ) : List AnalyticProfile :=
  (fixed.arguments i).map (AnalyticProfile.front u) ++ J.replayProfiles u fixed.shape i

theorem finalSelection.corresponds (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (init : I.Earlier O) (tail : E.Earlier Z)
    (matched : R.matchesThrough V O slot pw order accuracy offset C.changes.length)
    (thick : R.mode.fresh = 1) (a : ℕ) :
    AnalyticSite.corresponds R.mode.baseValue (J.replayProfiles R.mode.baseValue C.shape a)
      (C.sites a) (W.sites (W.shape.length - C.shape.length + a)) := by
  obtain ⟨sub, same⟩ := sel.shape
  have saved := sel.sites
  obtain ⟨_, ordered, hk, stable⟩ := sel
  have through (U : Endpoint source) (start : O.Earlier U) (last : U.Earlier E) :
      R.continuation W U pw := ⟨⟨_, ordered⟩, last.trans tail, O, hk, init, start, stable⟩
  have size := matched.1
  rw [C.structuralIndex_last] at size
  have result := (matched.2 W tail sub through slot (fun _ _ => rfl) a).2 thick
  rw [Position.active_sites, C.prefixInterval_full, C.prefixProfiles_last] at result
  rw [same, size, Nat.add_sub_cancel, saved]
  exact result

theorem finalSelection.signatures (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (init : I.Earlier O) (tail : E.Earlier Z)
    (matched : R.matchesThrough V O slot pw order accuracy offset C.changes.length)
    (thick : R.mode.fresh = 1) {fixed : PrefixData J} (agree : fixed.agrees C) (a : ℕ) :
    AnalyticSite.signatures (W.sites (W.shape.length - C.shape.length + a))
      (replayArguments R.mode.baseValue fixed a) := by
  have same := sel.corresponds init tail matched thick a
  rw [replayArguments, ← agree.1]
  exact same.signatures (agree.2.2.1 a)

#print axioms finalSelection.sites
#print axioms finalSelection.corresponds
#print axioms finalSelection.signatures

end LiftRequest
end Hilbert16.CleanRoom
