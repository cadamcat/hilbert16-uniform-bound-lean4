import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedInstructions
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MatchesAppend
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.OnePosition
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The assigned occurrence of a scalar store

Read the actual position from the final list. The chart at
that position is exactly the one where the new expression
was formed, even after later variables have been eliminated.
Source: `05-elimination.tex:264–281,310–332,408–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw t offset : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot τ : ℕ → ℕ}

namespace LiftRequest

set_option maxHeartbeats 1500000 in
theorem matchesThrough.store (prev : R.matchesThrough V O slot pw order accuracy offset t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none)
    {q : Position source (D.n + D.k)} (one : C.inside t = [q])
    (before : q.before = C.stage t) (after : (C.stage (t + 1)).d = q.before.d + 1)
    {f : q.before.Expression} (store : q.instruction = .absorb f)
    (start : O.Earlier E) (S : Segment E E Z)
    {g : E.Expression} (added : S.changes = [.store g])
    (kept : ∀ l ≤ q.before.d, τ l = slot l) (last : τ (q.before.d + 1) = E.d + 1)
    {p : CommonInputs q.before E R.mode.fresh} (keep : p.retains)
    (calls : R.placedCalls [] f g)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuation F E pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ q.before.d + 1, σ l = τ l) →
        R.matchedFormula F σ pw order accuracy p f g
          {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
            exponentOfCoordinates q.before.m γ < 0}) :
    R.matchesThrough (V.extend S) O τ pw order accuracy offset (t + 1) := by
  refine prev.append hc S.earlier ?_ ?_ ?_ ?_ ?_
  · rw [V.extend_changes, List.take_left]
  · simp only [V.extend_changes, added, List.length_append, List.length_map, List.length_singleton]
  · have empty : S.shape = [] := by rw [Segment.shape, added]; rfl
    rw [Segment.extend_shape_empty (S := S) V empty, prev.1, C.structuralIndex_unchanged hc inactive]
  · rwa [before] at kept
  intro P F tail initial through σ agree
  have item : (V.extend S).changes[V.changes.length]? =
      some (Change.cast V.sameFlag.symm V.sameFree.symm (.store g)) := by
    rw [V.extend_changes, added, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have ins : (Change.cast V.sameFlag.symm V.sameFree.symm (.store g)).instructions = [.absorb g] :=
    Change.instructions_cast _ _ _
  obtain ⟨w, single, atStage, step⟩ := (V.extend S).prefix_position tail initial item ins
  rw [V.extend_stage S le_rfl, V.stage_last] at atStage
  rw [after] at agree
  have active : q.storeOrSolve := by rw [Position.storeOrSolve, store]
  rw [one, single, List.filter_cons, ite_eq_left active, List.filter_nil]
  have extra : c.extraProfiles R.mode.baseValue = [] := by rw [Change.extraProfiles, inactive]; rfl
  rw [extra]
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have inside := C.inside_interval (q := q) lt (by rw [one]; exact List.mem_singleton_self _)
  have link : R.instructionMatch F σ pw order accuracy q w :=
    instructionMatch.of_store keep store atStage step
      ((agree _ le_rfl).trans last) (uses F (through E start S.earlier) σ agree)
  exact matchedRows.store link (Segment.interval_path inside).1 store atStage step calls

#print axioms matchesThrough.store

end LiftRequest
end Hilbert16.CleanRoom
