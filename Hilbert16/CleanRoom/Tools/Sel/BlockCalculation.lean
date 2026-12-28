import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.BlockCalculation
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.PositionStore
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # Finite precision for the scalar part of a square system, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r B j a N : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4200000 in

theorem assignedAtSel.stores (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (pw order accuracy : ℕ) (power : 1 ≤ pw)
    (s : ℕ) (writes : ∀ i < s, ∃ q ∈ C.interval j, D.positions (a + i) 1 = [q] ∧
      q.before = D.atStep (a + i) ∧ q.before.path.length = a + i ∧
      ∃ f : q.before.Expression, q.instruction = .absorb f)
    (small : ℕ) :
    ∃ required ≥ small, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k}
        {time slot : ℕ → ℕ} {budget depth : ℕ} {old : J.Earlier (D.atStep a)}
        {after : (D.atStep a).Earlier D} {p : CommonInputs (D.atStep a) E R.mode.fresh}
        {proj : CommonInputs J I 1}, required ≤ budget →
      R.assignedAtSel fr h dim old after p proj time slot pw B budget depth →
      ∃ (Y' : Fin (E.d + s + 1) → RealPacketField E.Tag E.F E.n E.b)
        (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
        (time' τ : ℕ → ℕ) (tail : E.Earlier H'.endpoint),
        (∀ l ≤ (D.atStep a).d, τ l = slot l) ∧
        R.blockStoresSel fr h H'.endpoint τ pw order accuracy a s [] ∧
        ∃ (old' : J.Earlier (D.atStep (a + s))) (after' : (D.atStep (a + s)).Earlier D)
          (p' : CommonInputs (D.atStep (a + s)) H'.endpoint R.mode.fresh),
          R.assignedAtSel fr (h.trans tail) dim old' after' p' proj time' τ pw B small depth := by
  induction s generalizing small with
  | zero =>
    refine ⟨small, le_rfl, ?_⟩
    intro E h dim time slot budget depth old after p proj fit prev
    exact ⟨E.slots, E.anchors, E.history, time, slot, Or.inl rfl, fun _ _ => rfl,
      blockStoresSel.empty R h slot pw order accuracy a, old, after, p, prev.weaken fit⟩
  | succ s ih =>
    obtain ⟨q, mem, one, before, length, f, store⟩ := writes s (Nat.lt_succ_self _)
    obtain ⟨mid, midLe, next⟩ := assignedAtSel.store (fr := fr) calculus moderate low index mem f store
      pw order accuracy small power
    obtain ⟨required, le, prior⟩ := ih (fun i hi => writes i (by omega)) mid
    refine ⟨required, midLe.trans le, ?_⟩
    intro E h dim time slot budget depth old after p proj fit prev
    obtain ⟨Y', B', H', time', τ, tail, kept, earlier, current⟩ := prior fit prev
    rw [← before] at current
    obtain ⟨_, _, p', pair⟩ := current
    obtain ⟨g, adm, ok, pos, can, σ, agree, last, calls, uses, following⟩ := next le_rfl pair
    let W := (H'.absorb g adm ok pos can).endpoint
    let step := (H'.storeSegment g adm ok pos can).earlier
    let sample := time' ∘ H'.endpoint.indexAt W step
    have write : q.instruction.writesSlot = some (q.before.d + 1) := by rw [store]; rfl
    have path := (Segment.interval_path mem).1
    have count := (D.write_at_position q path _ write).2.1
    rw [length] at count
    have le' : (D.atStep a).d ≤ q.before.d := by
      rw [before]
      exact (D.atStep_mono (Nat.le_add_right _ _)
        (length ▸ (D.ordered.length_before path).le)).d_le
    refine ⟨W.slots, W.anchors, W.history, sample, σ, tail.trans step,
      fun l hl => (agree l (hl.trans le')).trans (kept l hl), ?_, ?_⟩
    · have positive := pair.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
      exact earlier.append step (H'.absorb_anchorsKept g adm ok pos can step) positive
        one before count store (H'.absorb_instructions g adm ok pos can) ⟨g, rfl⟩
        agree last pair.row.2.2.1 (calls.placed pair.equation pair.row.1) uses
    · rw [length] at following
      exact following

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.stores
