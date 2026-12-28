import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRange
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PrefixExtension
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.MatchesAppend
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The next structural comparison at the end of a prefix, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,310–332,408–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw t offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {slot : ℕ → ℕ} {c : Change J.m J.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem testsThroughSel.append (prev : R.testsThroughSel fr V O pw order accuracy offset t)
    (tail : E.Earlier Z) (initial : W.changes.take V.changes.length = V.changes)
    (hc : C.changes[t]? = some c)
    (added : ∀ {P : Endpoint source} (F : Segment X I P),
      Z.Earlier P → F.changes.take W.changes.length = W.changes →
      (∀ U : Endpoint source, O.Earlier U → U.Earlier Z → R.continuationSel fr F U pw) →
      R.testsAtSel fr F pw order accuracy offset t c) :
    R.testsThroughSel fr W O pw order accuracy offset (t + 1) := by
  intro P F after extend through i hi d hd active
  have length := congrArg List.length initial
  rw [List.length_take] at length
  have sub := congrArg (List.take V.changes.length) extend
  rw [List.take_take, Nat.min_eq_left (by omega), initial] at sub
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
  · exact prev F (tail.trans after) sub (fun U start next => through U start (next.trans tail))
      i lt d hd active
  · obtain rfl := Option.some.inj (hc.symm.trans hd)
    exact added F after extend through

theorem matchesThroughSel.no_stores (prev : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tail : E.Earlier Z) (extend : W.changes.take V.changes.length = V.changes)
    (length : W.changes.length = V.changes.length + 1)
    (size : W.shape.length = offset + C.structuralIndex (t + 1))
    (hc : C.changes[t]? = some c)
    (absent : ∀ i ∈ c.instructions, i.writesSlot = none ∧ ¬ i.solves)
    (extra : c.extraProfiles R.mode.baseValue = [])
    {d : Change I.m I.k} (get : W.changes[V.changes.length]? = some d)
    (silent : ∀ i ∈ d.instructions, i.writesSlot = none) :
    R.matchesThroughSel fr W O slot pw order accuracy offset (t + 1) := by
  refine prev.append hc tail extend length size (fun _ _ => rfl) ?_
  intro P F after initial through σ agree
  have empty : (C.inside t).filter Position.storeOrSolve = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro q hq
    obtain ⟨nw, ns⟩ := C.no_stores_inside hc absent q hq
    unfold Position.storeOrSolve
    cases eq : q.instruction <;> rw [eq] at nw ns <;>
      simp [Instruction.writesSlot, Instruction.solves] at nw ns ⊢
  rw [empty, extra]
  have read := congrArg (fun l => l[V.changes.length]?) initial
  rw [List.getElem?_take_of_lt (by omega : V.changes.length < W.changes.length), get] at read
  apply matchedRowsSel.empty
  apply Position.no_writes
  intro q hq
  apply silent
  rw [← F.inside_instructions read]
  exact List.mem_map_of_mem hq

theorem testsThroughSel.no_solve (prev : R.testsThroughSel fr V O pw order accuracy offset t)
    (tail : E.Earlier Z) (initial : W.changes.take V.changes.length = V.changes)
    (hc : C.changes[t]? = some c)
    (noWidth : ∀ γ unit, ¬ c.factor (C.stage t) γ unit)
    (noSolve : ∀ a, D.instructions[C.boundary (t + 1) - 1]? = some a → ¬ a.solves)
    {j : ℕ} {d : Change I.m I.k} (hd : W.changes[j]? = some d) (active : d.shape.isSome)
    (index : W.structuralIndex j = offset + C.structuralIndex t)
    (absent : ∀ a ∈ d.instructions, ¬ a.solves) :
    R.testsThroughSel fr W O pw order accuracy offset (t + 1) := by
  refine prev.append tail initial hc ?_
  intro P F _ extend _
  have lt := (List.getElem?_eq_some_iff.mp hd).choose
  have get := congrArg (fun l => l[j]?) extend
  rw [List.getElem?_take_of_lt lt, hd] at get
  refine ⟨j, (List.getElem?_eq_some_iff.mp get).choose,
    (W.structuralIndex_prefix extend lt.le).1.trans index, d, get, active,
    fun γ unit h => False.elim (noWidth γ unit h), ?_, ?_⟩
  · intro _ act
    have none : ∀ a, P.instructions[F.boundary (j + 1) - 1]? = some a → ¬ a.solves := by
      intro a read
      obtain ⟨xs, last, eq, _⟩ := d.instructions_split
      have len := F.boundary_succ get
      rw [eq, List.length_append, List.length_singleton] at len
      rw [F.instruction_inside get (by omega) (by omega)] at read
      exact absent a (List.mem_of_getElem? read)
    rw [Segment.no_equations get none active, Segment.no_equations hc noSolve act, List.map_nil]
  intro _ _ _ _ _ _ solve
  exact False.elim (noSolve _ solve trivial)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.testsThroughSel.append
#print axioms Hilbert16.CleanRoom.LiftRequest.matchesThroughSel.no_stores
#print axioms Hilbert16.CleanRoom.LiftRequest.testsThroughSel.no_solve
