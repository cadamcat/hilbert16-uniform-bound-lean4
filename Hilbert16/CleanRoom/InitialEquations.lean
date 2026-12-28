import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRange
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontHistory
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEntry
import Hilbert16.CleanRoom.WidthEntry
import Hilbert16.Retest.PrefixSupport
/-! # The common equations before replaying the center

The initial stores have no structural entry. The first equation
has limiting transverse coordinate and the next step only
permutes ordinary inputs. Every remaining entry comes from
the corresponding center interval.
Source: `05-elimination.tex:233–239,254–269,408–418,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {V : Segment X I E} {C : Segment Y J D}
  {L : Layout C e r} {R : LiftRequest X I L}

def Transverse.equations : Transverse m k e → List GermTuple
  | .thickness c u _ => [GermTuple.transverse c u]
  | .promotion .. => []

namespace LiftRequest

theorem orderedThrough.initial_equations (history : R.orderedThrough V C.changes.length)
    (thick : R.mode.fresh = 1) (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c) :
    V.equations 0 = R.mode.equations ∧ V.equations 1 = [] ∧
      V.shape.length - C.shape.length = 2 := by
  obtain ⟨_, _, depth, extra, perm, rest, _, reorder, stores, changes, pair, _⟩ := history
  rw [List.take_length] at pair
  let pre := reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [Change.select]
  have none : pre.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp hc with left | right
    · rcases List.mem_append.mp left with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
        cases eq
      obtain ⟨_, _, _, rfl⟩ := (stores _ h).isStore
      cases eq
    obtain rfl := List.mem_singleton.mp right
    cases eq
  cases mode : R.mode with
  | promotion => rw [mode] at thick; cases thick
  | thickness c u floor =>
    rw [mode] at reorder changes
    obtain ⟨A, _, _, rfl⟩ := reorder
    let first := (Transverse.thickness (e := e) c u floor).withStored (I.d + 1 + extra.length)
    let second : Change I.m I.k := .affine (Fin.append c u) (Fin.cons (u 0) c) A
    have split : V.changes = pre ++ first :: second :: ([.select, .adjust] ++ rest) := by
      rw [changes]
      simp only [pre, first, second, List.append_assoc, List.cons_append, List.nil_append]
    have start : V.structuralIndex pre.length = 0 := by
      rw [Segment.structuralIndex, split, List.take_left, none]
      rfl
    have atFirst : V.changes[pre.length]? = some first := by
      rw [split, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have atNext : V.changes[pre.length + 1]? = some second := by
      rw [split, List.getElem?_append_right (Nat.le_succ _),
        show pre.length.succ - pre.length = 1 by omega]
      rfl
    have middle := V.structuralIndex_succ atFirst rfl
    rw [start, Nat.zero_add] at middle
    constructor
    · have h := Segment.thickness_entry atFirst (valid _ _ atFirst)
      rw [start] at h
      exact h
    constructor
    · have no : ∀ x, E.instructions[V.boundary (pre.length + 1 + 1) - 1]? = some x → ¬ x.solves := by
        intro x hx
        rw [(Segment.last_of_change atNext).1] at hx
        change some (.affine (Fin.append c u) (Fin.cons (u 0) c) A) = some x at hx
        cases hx
        exact fun h => h
      rw [← middle]
      exact Segment.no_equations atNext no rfl
    · have num : C.shape.length = (rest.filterMap Change.shape).length := pair.length_eq
      rw [num, Segment.shape, split, List.filterMap_append, none, List.nil_append]
      simp only [List.filterMap_cons, first, second, Transverse.withStored, Change.shape,
        List.cons_append, List.nil_append, List.length_cons]
      omega

def thicknessEquations (mode : Transverse m k e) (fixed : ℕ → List GermTuple) :
    ℕ → List GermTuple
  | 0 => mode.equations
  | 1 => []
  | a + 2 => (fixed a).map (GermTuple.front mode.baseValue)

theorem orderedThrough.all_equations (history : R.orderedThrough V C.changes.length)
    (thick : R.mode.fresh = 1) (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (paired : ∀ a, V.equations (V.shape.length - C.shape.length + a) =
      (C.equations a).map (GermTuple.front R.mode.baseValue))
    {fixed : PrefixData J} (agree : fixed.agrees C) :
    ∀ a, V.equations a = thicknessEquations R.mode fixed.equations a := by
  obtain ⟨first, reorder, length⟩ := history.initial_equations thick valid
  rintro (_ | _ | a)
  · exact first
  · exact reorder
  · rw [thicknessEquations, ← agree.2.1, ← paired, length]
    congr 1
    omega

#print axioms orderedThrough.all_equations
#print axioms orderedThrough.initial_equations

end LiftRequest
end Hilbert16.CleanRoom
