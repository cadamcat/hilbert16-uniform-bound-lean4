import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The width and equation comparisons of a prefix, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,295–332,439–493,653–673`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw t offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {slot time : ℕ → ℕ} {dim : I.k = O.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def testsAtSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E)
    (pw order accuracy offset i : ℕ) (c : Change J.m J.k) : Prop :=
  ∃ j < V.changes.length, V.structuralIndex j = offset + C.structuralIndex i ∧
    ∃ d, V.changes[j]? = some d ∧ d.shape.isSome ∧
    (∀ γ unit, c.factor (C.stage i) γ unit →
      ∃ (p : CommonInputs (C.stage i) (V.stage j) R.mode.fresh) (ν : Space (V.stage j).m)
        (mult : (V.stage j).Expression),
        p.retains ∧ HEq ν γ ∧ d.factor (V.stage j) ν mult ∧
        R.relativeSel fr V p R.ambientReferenceTransverse pw order accuracy
          ((C.stage i).history.value (.mul unit (.monomial γ))) ν mult) ∧
    (R.mode.fresh = 1 → c.shape.isSome →
      V.equations (V.structuralIndex j) =
        (C.equations (C.structuralIndex i)).map (GermTuple.front R.mode.baseValue)) ∧
    ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
      D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
      ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d' + 1)),
        E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
        R.ordinaryEquation (D.atStep (C.boundary (i + 1) - 1))
          (E.atStep (V.boundary (j + 1) - 1)) accuracy idx idx'

def testsThroughSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (O : Endpoint source)
    (pw order accuracy offset t : ℕ) : Prop :=
  ∀ {Z : Endpoint source} (F : Segment X I Z),
    E.Earlier Z → F.changes.take V.changes.length = V.changes →
    (∀ W : Endpoint source, O.Earlier W → W.Earlier E → R.continuationSel fr F W pw) →
    ∀ i < t, ∀ c, C.changes[i]? = some c → c.shape.isSome → R.testsAtSel fr F pw order accuracy offset i c

theorem testsThroughSel.skip (prev : R.testsThroughSel fr V O pw order accuracy offset t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none)
    (tail : E.Earlier Z) (initial : W.changes.take V.changes.length = V.changes) :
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
    simp [inactive] at active

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.testsThroughSel.skip
