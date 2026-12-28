import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.RegularFinish
import Hilbert16.CleanRoom.RegularPositions
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPassive
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FinishSpan
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.FreshSpan
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.IntervalSpan
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SingleStore
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # A regular coordinate change with a replayed operand, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,319–332,710–724`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B depth small used budget offset t d : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {u z : Space 1}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1) (Fin.append bU z)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1) (Fin.append bW z)}
  {BW : PacketRegimeWitness (YW 0).core}
  {time slot : ℕ → ℕ} {dim : I.k = O.k} {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 5200000 in

theorem assignedPrefixSel.regular_finish (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    {V : Segment X I HW.endpoint} {old : J.Earlier HU.endpoint} {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh}
    {operand : PacketFormula d (NU + 1) J.m J.k}
    (hc : C.changes[t]? = some (.regular bU z u operand))
    (before : C.stage t = HU.endpoint)
    (f : HU.endpoint.Expression) (same : Instruction.absorb f = .absorb operand)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (paid : readingBudget pw B used + 2 ≤ budget)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (prev : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth)
    (g : PacketFormula (dW + 1) (NW + 1) MW KW)
    (admW : Stage.wellFormed YW BW g)
    (okW : (HW.packet g).isSome) (posW : ((HW.packet g).get okW).Positive)
    (canW : Stage.canStore YW BW g okW)
    (charged : R.coveredFormula g)
    (calls : R.carriesCalls V.earlier f g)
    (values_sel : R.pairedValuesSel fr V.earlier V.sameFree p pw B (readingBudget pw B used + 2)
      (HU.value f) (HW.value g))
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F HW.endpoint pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ HU.endpoint.d, σ l = slot l) →
        R.matchedFormulaSel fr F σ pw order accuracy p f g
          {γ | γ ∈ (f.exposed HU.endpoint.instructions).exponents ∧
            exponentOfCoordinates HU.endpoint.m γ < 0}) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  obtain ⟨len, first, enter, swap, read, last⟩ :=
    Segment.fresh_indices (b₀ := bU) (z := z) (u := u) (f := operand)
      (g := Replacement.regularEquation d NU J.m J.k) hc rfl
  change D.instructions[C.boundary t]? = some (.absorb operand) at first
  rw [← same] at first
  have item := D.each_store _ _ first
  change Endpoint.storedStep (C.stage t) _ _ at item
  rw [before] at item
  obtain ⟨adm, ok, pos, can, next⟩ := item _ rfl
  obtain ⟨τ, kept, writer, size, stores, now⟩ := assignedAtSel.write (a := C.boundary t)
    (E := HW.endpoint) (g := g) calculus prev before first admW okW posW canW paid charged values_sel
      (calls.placed prev.equation prev.row.1) uses
  rw [← next] at now
  obtain ⟨_, _, p', pair⟩ := now
  let HU₁ := HU.absorb f adm ok pos can
  let HW₁ := HW.absorb g admW okW posW canW
  have firstStep := (HW.storeSegment g admW okW posW canW).earlier
  have step : R.intervalSpanSel fr V.earlier HW₁.endpoint τ pw order accuracy (C.boundary t) 1 [] :=
    stores.span
  obtain ⟨count, formula⟩ := Instruction.regular_slot same NU
  rw [← formula] at read
  have two : 2 ≤ readingBudget pw B used := by have := readingBudget.ge pw B used; omega
  have late : J.d < dU + 1 := Nat.lt_succ_of_le old.d_le
  obtain ⟨Y', B', H', tail, time', σ, following, agree, endSlot, span, final⟩ :=
    assignedAtSel.fresh_span (step := firstStep) (g := Replacement.regularEquation (dW + 1) NW MW KW)
      calculus HU₁ HW₁ next.symm enter swap read (.inl ⟨rfl, rfl⟩) pair step two late writer
  let target : Change MW KW := .regular bW z u g
  have expanded : H'.endpoint.instructions ++
      [.solve (Fin.append bW u) z (fun _ => Fin.last (dW + 1 + 1))] =
      HW.endpoint.instructions ++ target.instructions := by
    have wrote : HW₁.endpoint.instructions = HW.endpoint.instructions ++ [.absorb g] :=
      HW.absorb_instructions g admW okW posW canW
    rw [following, wrote]
    simp only [target, Change.instructions, Replacement.regular, Replacement.withFresh,
      List.append_assoc, List.cons_append, List.nil_append]
  have hm : MW = I.m := V.sameFlag.symm
  have hk : KW = I.k := V.sameFree.symm
  have active : (target.cast hm hk).shape.isSome := by
    unfold target
    rw [Change.regular_shape]
    rfl
  have shape : List.Forall₂ Shape.lifted (Change.regular bU z u operand).shape.toList
      (target.cast hm hk).shape.toList := by
    unfold target
    rw [Change.regular_shape]
    exact .cons ⟨rfl, rfl⟩ .nil
  have ordered := lift.2.2.2.1
  have pre : R.inputsAtAnchorSel fr V (C.stage t) HW.endpoint R.ambientReferenceTransverse pw order accuracy := by
    rw [before]
    exact (prev.row.boundary (V := V) ordered.1 ordered.2.1).inputs
      (by have := readingBudget.ge pw B used; omega)
  have extend : ∀ i ≤ (C.stage t).d, σ i = slot i := by
    rw [before]
    intro i hi
    exact (agree _ (Nat.le_succ_of_le hi)).trans (kept _ hi)
  change dU + 1 = d at count
  rw [← count] at last
  refine assignedPrefixSel.finish_span (s := 4) (target := target) (proj := proj) (used := used)
    calculus hc rfl rfl enough fit ref ord lift paired tests pre H' tail V.sameFree extend
    endSlot span last expanded rfl active shape (by intro t h; cases h; trivial)
    (V.validChange_of_structural _ _ (Change.Structural.cast _ _ (c := target) trivial)) final ?_
  intro P F _ γ unit factor
  exact False.elim factor.2

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.regular_finish
