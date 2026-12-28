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
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PairedEquationGerms
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.SolvedChange
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixExtension
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The common equation at a structural change, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–269,319–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw t j offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {initial : Segment X I Z} {c : Change J.m J.k} {d : Change I.m I.k}
  {l l' dU dW q : ℕ} {bU : Space l} {bW : Space l'} {v : Space q}
  {idx : Fin q → Fin (dU + 1)} {idx' : Fin q → Fin (dW + 1)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem testsAtSel.solved (hc : C.changes[t]? = some c)
    (get : initial.changes[j]? = some d) (active : d.shape.isSome)
    (position : initial.structuralIndex j = offset + C.structuralIndex t)
    (tail : Z.Earlier E) (extend : V.changes.take initial.changes.length = initial.changes)
    (old : D.instructions[C.boundary (t + 1) - 1]? = some (.solve bU v idx))
    (new : Z.instructions[initial.boundary (j + 1) - 1]? = some (.solve bW v idx'))
    (before : D.atStep (C.boundary (t + 1) - 1) = U)
    (after : Z.atStep (initial.boundary (j + 1) - 1) = W)
    (equation : R.pairedEquation U W accuracy idx idx')
    (width : ∀ γ unit, c.factor (C.stage t) γ unit →
      ∃ (p : CommonInputs (C.stage t) (V.stage j) R.mode.fresh) (ν : Space (V.stage j).m)
        (mult : (V.stage j).Expression),
        p.retains ∧ HEq ν γ ∧ d.factor (V.stage j) ν mult ∧
        R.relativeSel fr V p R.ambientReferenceTransverse pw order accuracy
          ((C.stage t).history.value (.mul unit (.monomial γ))) ν mult) :
    R.testsAtSel fr V pw order accuracy offset t c := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have atj := congrArg (fun l => l[j]?) extend
  rw [List.getElem?_take_of_lt lt, get] at atj
  obtain ⟨actual, eq⟩ := tail.instruction_at new
  refine ⟨j, (List.getElem?_eq_some_iff.mp atj).choose,
    (initial.structuralIndex_prefix extend lt.le).1.trans position, d, atj, active, width, ?_, ?_⟩
  · intro thick act
    have read : E.instructions[V.boundary (j + 1) - 1]? = some (.solve bW v idx') := by
      rw [(initial.structuralIndex_prefix extend lt).2]
      exact actual
    have pair : R.pairedEquation (D.atStep (C.boundary (t + 1) - 1))
        (E.atStep (V.boundary (j + 1) - 1)) accuracy idx idx' := by
      rw [(initial.structuralIndex_prefix extend lt).2, eq, after, before]
      exact equation
    exact pair.entries hc atj act active old read thick
  intro l₀ q₀ d₀ b₀ v₀ i₀ solve
  have same := Option.some.inj (old.symm.trans solve)
  cases same
  rw [(initial.structuralIndex_prefix extend lt).2, eq, after, before]
  exact ⟨_, _, bW, idx', actual, equation.1⟩

theorem pairedAtSel.solved
    (get : V.changes[j]? = some d) (active : d.shape.isSome)
    (start : O.Earlier (V.stage j)) (finish : O.Earlier (V.stage (j + 1)))
    (pre : R.inputsAtAnchorSel fr V (C.stage t) (V.stage j) R.ambientReferenceTransverse pw order accuracy)
    (post : R.inputsAtAnchorSel fr V (C.stage (t + 1)) (V.stage (j + 1))
      R.ambientReferenceTransverse pw order accuracy)
    (old : D.instructions[C.boundary (t + 1) - 1]? = some (.solve bU v idx))
    (new : E.instructions[V.boundary (j + 1) - 1]? = some (.solve bW v idx'))
    (before : D.atStep (C.boundary (t + 1) - 1) = U)
    (after : E.atStep (V.boundary (j + 1) - 1) = W)
    (through : O.Earlier W)
    (trial : R.trialAtAnchorSel fr V U W R.ambientReferenceTransverse pw order accuracy l l' idx idx')
    (tube : R.tubeAtAnchorSel fr V U (C.stage (t + 1)) W (V.stage (j + 1))
      R.ambientReferenceTransverse pw pw order accuracy l l' idx idx') :
    R.pairedAtSel fr V O R.ambientReferenceTransverse pw order accuracy t j := by
  refine ⟨⟨d, get, active⟩, start, finish, pre, post, ?_⟩
  intro l₀ q₀ d₀ b₀ v₀ i₀ solve
  have same := Option.some.inj (old.symm.trans solve)
  cases same
  rw [before, after]
  exact ⟨_, _, bW, idx', new, through, trial, tube⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.testsAtSel.solved
#print axioms Hilbert16.CleanRoom.LiftRequest.pairedAtSel.solved
