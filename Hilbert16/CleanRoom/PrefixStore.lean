import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedStore
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchesStore
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OnePosition
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionStore
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The scalar store step of the lift

Fix the next store in the center calculation. Choose the
finite earlier precision, then extend the lifted segment and
all of its comparisons with the actual computed expression.
The structural index and all earlier tests are unchanged.
Source: `05-elimination.tex:264–281,310–332,439–493,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r B t : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.store (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} {N : ℕ} (moderate : R.Moderate powers N)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    {d n : ℕ} {f : PacketFormula d n J.m J.k} (hc : C.changes[t]? = some (.store f))
    (pw order accuracy small : ℕ) (power : 1 ≤ pw) :
    ∃ required ≥ small, R.assignedPrefix pw B order accuracy t required →
      R.assignedPrefix pw B order accuracy (t + 1) small := by
  obtain ⟨q, one, before, store, length⟩ :=
    C.one_position (a := .absorb f) hc rfl
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have inside := C.inside_interval (q := q) lt (by rw [one]; exact List.mem_singleton_self _)
  have path := (Segment.interval_path inside).1
  have write : q.instruction.writesSlot = some d := by rw [store]; rfl
  obtain ⟨_, count, g, eq, _⟩ := D.write_at_position q path d write
  have index := (C.boundaries_mono lt.le).2.trans_eq C.structuralIndex_last
  obtain ⟨required, le, step⟩ := assignedAt.store calculus moderate low index inside g eq
    pw order accuracy small power
  refine ⟨required, le, ?_⟩
  rintro ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, atStep⟩
  rw [← before] at atStep
  obtain ⟨old, after, p, proj, values⟩ := atStep
  obtain ⟨v, adm, ok, pos, can, τ, kept, last, calls, uses, next⟩ := step le_rfl values
  let S := H.storeSegment v adm ok pos can
  have inactive : (Change.store f).shape = none := rfl
  have eqStage : D.atStep (q.before.path.length + 1) = C.stage (t + 1) :=
    congrArg D.atStep length
  have size : (C.stage (t + 1)).d = q.before.d + 1 := by rw [← eqStage]; exact count
  have start := lift.2.2.2.2.2.2.1
  have matched := paired.store hc inactive one before size eq start S
    (g := v) rfl kept last values.row.2.2.1 (calls.placed values.equation values.row.1) uses
  have positive := values.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
  have more := liftedThrough.store time H (lift.skip hc inactive) positive v adm ok pos can
  have test : R.testsThrough (V.extend S) O pw order accuracy offset (t + 1) :=
    tests.skip (W := V.extend S) hc inactive S.earlier (by
      rw [V.extend_changes, List.take_left])
  obtain ⟨_, _, _, output⟩ := next
  exact assignedPrefix.of_stage eqStage more matched test output

#print axioms assignedPrefix.store

end Hilbert16.CleanRoom.LiftRequest
