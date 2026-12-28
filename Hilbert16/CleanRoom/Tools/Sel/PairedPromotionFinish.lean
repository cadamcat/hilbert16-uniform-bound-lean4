import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AfterOpening
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPromotionFinish
import Hilbert16.CleanRoom.PairedPromotionValid
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.PromotionPair
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.PromotionShape
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplayRemainder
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
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPassive
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FinishSpan
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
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
import Hilbert16.CleanRoom.Tools.Sel.PromotionSpan
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SingleStore
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthPositions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Solving the lifted promotion on the next pair of charts, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:103–115,254–269,295–332,439–493`.  -/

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
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1) (Fin.append bU (0 : Space 1))}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1) (Fin.append bW (0 : Space 1))}
  {BW : PacketRegimeWitness (YW 0).core}
  {time slot : ℕ → ℕ} {dim : I.k = O.k} {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 6500000 in

theorem assignedPrefixSel.promotion_finish (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    {V : Segment X I HW.endpoint} {old : J.Earlier HU.endpoint} {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh}
    {orig : Promotion NU J.m J.k} {prior : Option (PacketFormula d (NU + 1) J.m J.k)}
    (hc : C.changes[t]? = some (.promotion d bU orig prior))
    (origin : ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j) (InputPlace.residual orig.residual))
    (before : C.stage t = HU.endpoint)
    (w : StageWidth HU.endpoint)
    (same : Instruction.absorb w.formula = .absorb (orig.width.corrected prior).formula)
    (exponent : HEq w.exponent orig.exponent)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (paid : readingBudget pw B used ≤ budget)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (prev : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth)
    (v : StageWidth HW.endpoint) (reg : v.Regular HW.endpoint) (equal : HEq v.exponent w.exponent)
    (g : HW.endpoint.Expression)
    (factor : v.unit = .mul (.logUnit orig.constant (PacketFormula.pad p.ordinary orig.remainder)) g)
    (corrected : Correction HW.endpoint (some g))
    (charged : R.coveredFormula v.formula)
    (calls : R.carriesPromotion V.earlier w.formula v.formula (PacketFormula.pad p.ordinary orig.remainder))
    (values_sel : R.pairedValuesSel fr V.earlier V.sameFree p pw B (readingBudget pw B used)
      (w.current HU.endpoint) (v.current HW.endpoint))
    (relative : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F HW.endpoint pw →
      R.relativeSel fr F p R.ambientReferenceTransverse pw order accuracy
        (w.current HU.endpoint) v.exponent v.unit)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F HW.endpoint pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ HU.endpoint.d, σ l = slot l) →
        R.matchedFormulaSel fr F σ pw order accuracy p w.formula v.formula
          {γ | γ ∈ (w.formula.exposed HU.endpoint.instructions).exponents ∧
            exponentOfCoordinates HU.endpoint.m γ < 0}) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  obtain ⟨first, read, last⟩ := Segment.promotion_indices hc
  change D.instructions[C.boundary t]? = some (.absorb (orig.width.corrected prior).formula) at first
  rw [← same] at first
  have item := D.each_store _ _ first
  change Endpoint.storedStep (C.stage t) _ _ at item
  rw [before] at item
  obtain ⟨adm, ok, pos, can, next⟩ := item _ rfl
  obtain ⟨okW, posW, canW, _⟩ := reg.store calculus
  have admW := reg.admissible
  obtain ⟨τ, kept, writer, size, stores, now⟩ := assignedAtSel.write (a := C.boundary t)
    (E := HW.endpoint) (g := v.formula) calculus prev before first admW okW posW canW paid charged values_sel
      (calls.placed prev.equation prev.row.1 prev.row.2.2.1) uses
  rw [← next] at now
  obtain ⟨_, _, p', pair⟩ := now
  let HU₁ := HU.absorb w.formula adm ok pos can
  let HW₁ := HW.absorb v.formula admW okW posW canW
  have firstStep := (HW.storeSegment v.formula admW okW posW canW).earlier
  have step : R.intervalSpanSel fr V.earlier HW₁.endpoint τ pw order accuracy (C.boundary t) 1 [(OrdinaryBase.front R.mode.baseValue
      HU.endpoint.ordinaryBase).coordinates (PacketFormula.logSupport (Fin.cons 0 orig.remainder : Space (NU + 1 + 1)))] :=
    stores.span
  obtain ⟨count, formula⟩ := Instruction.promotion_slot same NU orig.sign
  rw [← formula] at read
  have two : 2 ≤ readingBudget pw B used := by have := readingBudget.ge pw B used; omega
  have late : J.d < dU + 1 := Nat.lt_succ_of_le old.d_le
  obtain ⟨Y', B', H', tail, time', σ, following, agree, endSlot, span, final⟩ :=
    assignedAtSel.promotion_span (step := firstStep) calculus HU₁ HW₁ next.symm orig.sign
      read pair step two late writer
  have free : J.k = KW := (Endpoint.inputAt_free old).choose.trans p.free.symm
  have dimW : NW = NU + R.mode.fresh := by
    have size : NW + 1 = NU + 1 + R.mode.fresh := p.count
    omega
  obtain ⟨q, keep, exp, sign, width⟩ :=
    orig.recovered v g p.ordinary free dimW prev.row.2.2.1 factor
  let target : Change MW KW := .promotion (dW + 1) bW q (some g)
  have expanded : H'.endpoint.instructions ++
      [.solve bW (0 : Space 1) (fun _ => Fin.last (dW + 1 + 1))] =
      HW.endpoint.instructions ++ target.instructions := by
    have wrote : HW₁.endpoint.instructions = HW.endpoint.instructions ++ [.absorb v.formula] :=
      HW.absorb_instructions v.formula admW okW posW canW
    rw [following, wrote, width, ← sign]
    simp only [target, Change.instructions, Replacement.promotion, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl
  have hm : MW = I.m := V.sameFlag.symm
  have hk : KW = I.k := V.sameFree.symm
  have sameExp : HEq q.exponent orig.exponent := (heq_of_eq exp).trans (equal.trans exponent)
  obtain ⟨active, shape, head, structural⟩ :=
    Change.cast_promotion_shape hm hk bW q g bU orig prior free sameExp keep
  have ordered := lift.2.2.2.1
  have path := ordered.paired_residual hc origin keep dimW
  have valid := Segment.valid_replayed_promotion HW V bW q g ordered.after_opening path
    corrected (width ▸ reg)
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
  refine assignedPrefixSel.finish_span (s := 2) (target := target) (proj := proj) (used := used)
    calculus hc rfl rfl enough fit ref ord lift paired tests pre H' tail V.sameFree extend
    endSlot span last expanded rfl active shape (by intro t h; cases h; trivial) valid final ?_
  intro P F later
  rw [before]
  intro ν unit oldFactor
  have firstOld : (Change.promotion d bU orig prior).instructions.head? = some (.absorb w.formula) := by
    rw [same]
    rfl
  obtain ⟨rfl, rfl⟩ := Change.factor_unique w firstOld oldFactor
  have firstNew : (target.cast hm hk).instructions.head? = some (.absorb v.formula) := by
    rw [width]
    exact head
  exact ⟨p, v.exponent, v.unit, prev.row.2.2.1, equal,
    Change.factor_of_width _ v firstNew structural, relative F later⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.promotion_finish
