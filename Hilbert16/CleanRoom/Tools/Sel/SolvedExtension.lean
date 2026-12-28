import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontPair
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedEquationGerms
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.SolvedExtension
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.FrontComparison
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.Sel.MatchesAppend
import Hilbert16.CleanRoom.Tools.Sel.MatchesStore
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PrefixExtension
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SolvedChange
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The lift through the last equation of a change, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,408–435,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw B depth budget t offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U W Z U' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {c : Change J.m J.k} {d : Change E.m E.k}
  {l l' dU dW q : ℕ} {bU : Space l} {bW : Space l'} {v : Space q}
  {idx : Fin q → Fin (dU + 1)} {idx' : Fin q → Fin (dW + 1)}
  {dim : I.k = O.k} {time time' slot τ : ℕ → ℕ}
  {old : J.Earlier U'} {after : U'.Earlier D} {p : CommonInputs U' Z R.mode.fresh}
  {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4200000 in

theorem assignedPrefixSel.solved_change (hc : C.changes[t]? = some c) (active : c.shape.isSome)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (pre : R.inputsAtAnchorSel fr V (C.stage t) E R.ambientReferenceTransverse pw order accuracy)
    (fit : order + accuracy ≤ budget)
    (S : Segment E E Z) (one : S.changes = [d])
    (target : (d.cast V.sameFlag.symm V.sameFree.symm).shape.isSome)
    (shape : List.Forall₂ Shape.lifted c.shape.toList
      (d.cast V.sameFlag.symm V.sameFree.symm).shape.toList)
    (recorded : ∀ t, d.shape = some t → t.written)
    (valid : (V.extend S).validChange V.changes.length (d.cast V.sameFlag.symm V.sameFree.symm))
    (endStage : U' = C.stage (t + 1))
    (next : R.assignedAtSel fr (V.extend S).earlier (V.extend S).sameFree old after
      p proj time' τ pw B budget depth)
    (stable : O.StableThrough Z (fun j => Fin.cast dim (R.retention.free (fr j)))
      ((V.extend S).hitScale R.ambientReferenceTransverse) pw)
    (through : O.Earlier W)
    (close : W.Earlier Z)
    (last : Z.instructions = W.instructions ++ [.solve bW v idx'])
    (sourceLast : D.instructions[C.boundary (t + 1) - 1]? = some (.solve bU v idx))
    (before : D.atStep (C.boundary (t + 1) - 1) = U)
    (equation : R.pairedEquation U W accuracy idx idx')
    (trial : R.trialAtAnchorSel fr (V.extend S) U W R.ambientReferenceTransverse pw order accuracy l l' idx idx')
    (tube : R.tubeAtAnchorSel fr (V.extend S) U U' W Z R.ambientReferenceTransverse
      pw pw order accuracy l l' idx idx')
    (kept : ∀ i ≤ (C.stage t).d, τ i = slot i)
    (added : ∀ {P : Endpoint source} (F : Segment X I P),
      Z.Earlier P → (∀ H : Endpoint source, O.Earlier H → H.Earlier Z → R.continuationSel fr F H pw) →
      ∀ σ : ℕ → ℕ, (∀ i ≤ U'.d, σ i = τ i) →
        R.matchedRowsSel fr F σ pw order accuracy (c.extraProfiles R.mode.baseValue)
          ((C.inside t).filter Position.storeOrSolve) (P.positions E.path.length d.instructions.length))
    (width : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      ∀ γ unit, c.factor (C.stage t) γ unit →
      ∃ (p : CommonInputs (C.stage t) E R.mode.fresh) (ν : Space E.m) (mult : E.Expression),
        p.retains ∧ HEq ν γ ∧ (d.cast V.sameFlag.symm V.sameFree.symm).factor E ν mult ∧
        R.relativeSel fr F p R.ambientReferenceTransverse pw order accuracy
          ((C.stage t).history.value (.mul unit (.monomial γ))) ν mult) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) budget := by
  let B' := V.extend S
  let j := V.changes.length
  obtain ⟨sub, len, get, index, preEq, postEq, left, right⟩ := Segment.next_change (S := S) V one
  have lt : j < B'.changes.length := by rw [len]; exact Nat.lt_succ_self _
  have size : B'.shape.length = V.shape.length + 1 := by
    rw [← B'.structuralIndex_last, len, B'.structuralIndex_succ get target, index]
  obtain ⟨written, predecessor⟩ := Segment.last_instruction close last
  rw [← right] at written predecessor
  obtain ⟨reads, stored, validOld, ordered, pairs, init, start, _, _, room, slices⟩ := lift
  have finish := start.trans S.earlier
  have post := next.row.boundary (V := B') ordered.1 ordered.2.1
  have pair : R.pairedAtSel fr B' O R.ambientReferenceTransverse pw order accuracy t j := by
    refine pairedAtSel.solved get target (by rw [preEq]; exact start) (by rw [postEq]; exact finish)
      ?_ ?_ sourceLast written before predecessor through trial ?_
    · rw [preEq]
      exact pre
    · rw [postEq, ← endStage]
      exact post.inputs fit
    · rw [postEq, ← endStage]
      exact tube
  refine assignedPrefixSel.of_stage (dim := dim) (V := V.extend S) (offset := offset) endStage ?_ ?_ ?_ next
  · refine ⟨reads.extend S, stored.extend S, ?_, ordered.append hc S ?_ ?_,
      pairs.next hc active S size lt index pair, init, finish, stable, next.equation,
      room.extend S (S.uncut_of_single one (Change.not_narrow_of_shape _ _ target)),
      S.earlier.cutsKeepSlices_uncut slices (S.uncut_of_single one (Change.not_narrow_of_shape _ _ target))⟩
    · intro i h hi
      by_cases small : i < j
      · exact V.extend_valid_prefix S validOld i small h hi
      have bound := (List.getElem?_eq_some_iff.mp hi).choose
      obtain rfl : i = j := by omega
      obtain rfl := Option.some.inj (get.symm.trans hi)
      exact valid
    · rw [one, List.map_singleton, List.filterMap_cons, List.filterMap_nil]
      cases he : (d.cast V.sameFlag.symm V.sameFree.symm).shape <;> simpa [he] using shape
    · intro thick
      have front : (B'.stage (j + 1)).ordinaryBase =
          OrdinaryBase.front R.mode.baseValue (C.stage (t + 1)).ordinaryBase := by
        rw [postEq, ← endStage]
        exact p.ordinaryBase next.row.2.2.1 thick
          (next.equation.first thick next.row.1.tendsto_atTop)
      have basis := Segment.replayed_solve hc get active shape
        (Change.written_cast _ _ recorded) sourceLast written front
      rw [one, List.map_singleton, List.filterMap_cons, List.filterMap_nil]
      cases he : (d.cast V.sameFlag.symm V.sameFree.symm).shape <;> simpa [he] using basis
  · refine paired.append hc S.earlier sub len ?_ kept ?_
    · rw [size, paired.1, C.structuralIndex_succ hc active, Nat.add_assoc]
    intro P F later extend now σ agree
    have read := congrArg (fun l => l[j]?) extend
    rw [List.getElem?_take_of_lt lt, get] at read
    rw [F.inside_positions read, (B'.structuralIndex_prefix extend lt.le).2, left,
      Change.instructions_cast]
    exact added F later now σ (by rw [endStage]; exact agree)
  · refine tests.append S.earlier sub hc ?_
    intro P F later extend now
    refine testsAtSel.solved hc get target (index.trans paired.1) later extend sourceLast written
      before predecessor equation ?_
    have first : F.stage j = E := by
      rw [Segment.stage, (B'.structuralIndex_prefix extend lt.le).2, left,
        (S.earlier.trans later).atStep_length]
    rw [first]
    exact width F (now E start S.earlier)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.solved_change
