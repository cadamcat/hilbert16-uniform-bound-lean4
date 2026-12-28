import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SpanMatch
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.Sel.AssignedInstructions
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InstructionMatch
import Hilbert16.CleanRoom.Tools.Sel.IntervalSpan
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The assigned solve after the preceding comparisons

The equation indices of the last instruction are the final
assigned images of the selected components. Both occurrences
stay in the same interval through later extensions.
Source: `05-elimination.tex:264–281,319–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {slot : ℕ → ℕ} {c : Change J.m J.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem intervalSpanSel.match_solve (hc : C.changes[t]? = some c)
    (span : R.intervalSpanSel fr h W slot pw order accuracy (C.boundary t) s (c.extraProfiles R.mode.baseValue))
    (size : c.instructions.length = s + 1)
    {q l d l' d' : ℕ} {b : Space l} {b' : Space l'} {v : Space q}
    {idx : Fin q → Fin (d + 1)} {idx' : Fin q → Fin (d' + 1)}
    (count : (D.atStep (C.boundary t + s)).d = d)
    (beginning : O.Earlier E) (endStep : W.Earlier Z)
    (old : D.instructions[C.boundary t + s]? = some (.solve b v idx))
    (last : Z.instructions = W.instructions ++ [.solve b' v idx'])
    (same : ∀ i, (idx' i).val = slot (idx i).val)
    {P : Endpoint source} (F : Segment X I P)
    (later : Z.Earlier P)
    (now : ∀ U : Endpoint source, O.Earlier U → U.Earlier Z → R.continuationSel fr F U pw)
    (σ : ℕ → ℕ) (agree : ∀ i ≤ d, σ i = slot i) :
    R.matchedRowsSel fr F σ pw order accuracy (c.extraProfiles R.mode.baseValue)
      ((C.inside t).filter Position.storeOrSolve) (P.positions E.path.length (s + 1)) := by
  obtain ⟨_, length, _, matched⟩ := span
  have main := matched F (endStep.trans later)
    (fun U start tail => now U (beginning.trans start) (tail.trans endStep)) σ
    (by rw [count]; exact agree)
  have read : Z.instructions[W.path.length]? = some (.solve b' v idx') := by
    rw [last, ← show W.instructions.length = W.path.length from List.length_map _,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨w, singleton, step, _⟩ := later.position_one read
  obtain ⟨u, done, solved, _⟩ := Endpoint.positions_one old
  have keep : [u].filter Position.storeOrSolve = [u] := by
    simp [Position.storeOrSolve, solved]
  have link : R.instructionMatchSel fr F σ pw order accuracy u w :=
    instructionMatchSel.of_solve solved step (fun i =>
      (same i).trans (agree _ (Nat.le_of_lt_succ (idx i).isLt)).symm)
  rw [C.inside_positions hc, size, D.positions_split, P.positions_split, done, ← length, singleton,
    List.filter_append, keep]
  exact main.append_plain (matchedRowsSel.solve link (by rw [solved]; rfl) (by rw [step]; rfl))

#print axioms intervalSpanSel.match_solve

end Hilbert16.CleanRoom.LiftRequest
