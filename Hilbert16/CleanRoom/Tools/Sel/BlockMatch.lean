import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BlockMatch
import Hilbert16.CleanRoom.BlockPositions
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.Sel.AssignedInstructions
import Hilbert16.CleanRoom.Tools.Sel.BlockList
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InstructionMatch
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The stores and the single solve in a block

The passive entry adds no scalar. The subsequent stores
and the solve occur in order, and the solve selects the
images of exactly the old component indices.
Source: `05-elimination.tex:264–281,319–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw t d l q s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {c : Space l} {v : Space q}
  {fs : ∀ i : Fin s, PacketFormula (d + i.val + 1) (l + q) J.m J.k}
  {idx : Fin q → Fin (d + s + 1)} {h : I.Earlier E} {τ : ℕ → ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem blockStoresSel.match_solve (hc : C.changes[t]? = some (.block d c v fs idx))
    (stores : R.blockStoresSel fr h W τ pw order accuracy (C.boundary t + 1) s [])
    (count : (D.atStep (C.boundary t + 1 + s)).d = d + s)
    (beginning : O.Earlier E) (endStep : W.Earlier Z)
    {l' d' a : ℕ} {b' : Space l'} {idx' : Fin q → Fin (d' + 1)}
    (first : E.path.length = a + 1) (enter : E.instructions[a]? = some (.passive v))
    (last : Z.instructions = W.instructions ++ [.solve b' v idx'])
    (same : ∀ i, (idx' i).val = τ (idx i).val)
    {P : Endpoint source} (F : Segment X I P)
    (later : Z.Earlier P)
    (now : ∀ U : Endpoint source, O.Earlier U → U.Earlier Z → R.continuationSel fr F U pw)
    (σ : ℕ → ℕ) (agree : ∀ i ≤ d + s, σ i = τ i) :
    R.matchedRowsSel fr F σ pw order accuracy []
      ((C.inside t).filter Position.storeOrSolve) (P.positions a (1 + s + 1)) := by
  obtain ⟨prior, length, _, _, matched⟩ := stores
  have main := matched F (endStep.trans later)
    (fun U start tail => now U (beginning.trans start) (tail.trans endStep)) σ
    (by rw [count]; exact agree)
  have read : Z.instructions[W.path.length]? = some (.solve b' v idx') := by
    rw [last, ← show W.instructions.length = W.path.length from List.length_map _,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨w, singleton, step, _⟩ := later.position_one read
  obtain ⟨p', entered', passive', _⟩ := (prior.trans (endStep.trans later)).position_one enter
  obtain ⟨p, entered, passive, _⟩ := Endpoint.positions_one (Segment.block_first hc)
  obtain ⟨u, done, solved, _⟩ := Endpoint.positions_one (Segment.block_last hc)
  have skip : [p].filter Position.storeOrSolve = [] := by
    simp [Position.storeOrSolve, passive]
  have keep : [u].filter Position.storeOrSolve = [u] := by
    simp [Position.storeOrSolve, solved]
  have link : R.instructionMatchSel fr F σ pw order accuracy u w :=
    instructionMatchSel.of_solve solved step (fun i =>
      (same i).trans (agree _ (Nat.le_of_lt_succ (idx i).isLt)).symm)
  have size : (Change.block d c v fs idx).instructions.length = 1 + s + 1 := by
    simp only [Change.instructions, Replacement.system, List.length_cons, List.length_append,
      List.length_ofFn, List.length_nil]
    omega
  rw [C.inside_positions hc, size, D.positions_split _ (1 + s) 1, D.positions_split _ 1 s,
    P.positions_split _ (1 + s) 1, P.positions_split _ 1 s, ← Nat.add_assoc (C.boundary t) 1 s,
    ← Nat.add_assoc a 1 s, entered, done, ← first, ← length, singleton,
    List.filter_append, List.filter_append, skip, keep]
  have silent : (P.positions a 1).flatMap Position.sites = [] := by
    rw [entered']
    simp only [List.flatMap_cons, List.flatMap_nil, p'.no_sites (by rw [passive']; rfl),
      List.nil_append]
  exact ((matchedRowsSel.empty silent).append main.active).append_plain
    (matchedRowsSel.solve link (by rw [solved]; rfl) (by rw [step]; rfl))

#print axioms blockStoresSel.match_solve

end Hilbert16.CleanRoom.LiftRequest
