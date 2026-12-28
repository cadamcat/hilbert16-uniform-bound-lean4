import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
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
import Hilbert16.CleanRoom.PrefixProfiles
import Hilbert16.CleanRoom.ReadsRoom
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
import Hilbert16.CleanRoom.Through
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
import Hilbert16.CleanRoom.WidthFinish
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthPositions
import Hilbert16.CleanRoom.WidthShape
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Solving the replayed width equation, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,295–332,345–352,439–493,917–926`.  -/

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
  {u : Space 1}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1) (Fin.append bU (0 : Space 1))}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1) (Fin.append bW (0 : Space 1))}
  {BW : PacketRegimeWitness (YW 0).core}
  {time slot : ℕ → ℕ} {dim : I.k = O.k} {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 6500000 in

theorem assignedPrefixSel.floor_finish (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    {V : Segment X I HW.endpoint} {old : J.Earlier HU.endpoint} {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh}
    {c : Change J.m J.k} {floor : ThicknessFloor d NU J.m J.k}
    (hc : C.changes[t]? = some c)
    (steps : c.instructions = Replacement.thickness bU u floor)
    (form : c.floorShape bU u floor)
    (before : C.stage t = HU.endpoint)
    (w : StageWidth HU.endpoint) (same : Instruction.absorb w.formula = .absorb floor.width.formula)
    (exponent : HEq w.exponent floor.width.exponent)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (paid : readingBudget pw B used + 2 ≤ budget)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (prev : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth)
    (v : StageWidth HW.endpoint) (reg : v.Regular HW.endpoint) (equal : HEq v.exponent w.exponent)
    (charged : R.coveredFormula v.formula)
    (calls : R.carriesCalls V.earlier w.formula v.formula)
    (values_sel : R.pairedValuesSel fr V.earlier V.sameFree p pw B (readingBudget pw B used + 2)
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
  obtain ⟨len, first, enter, swap, read, last⟩ :=
    Segment.fresh_indices (b₀ := bU) (z := 0) (u := u) (f := floor.width.formula)
      (g := Replacement.widthEquation d NU J.m J.k floor.power) hc steps
  change D.instructions[C.boundary t]? = some (.absorb floor.width.formula) at first
  rw [← same] at first
  have item := D.each_store _ _ first
  change Endpoint.storedStep (C.stage t) _ _ at item
  rw [before] at item
  obtain ⟨adm, ok, pos, can, next⟩ := item _ rfl
  obtain ⟨okW, posW, canW, _⟩ := reg.store calculus
  have admW := reg.admissible
  obtain ⟨τ, kept, writer, size, stores, now⟩ := assignedAtSel.write (a := C.boundary t)
    (E := HW.endpoint) (g := v.formula) calculus prev before first admW okW posW canW paid charged values_sel
      (calls.placed prev.equation prev.row.1) uses
  rw [← next] at now
  obtain ⟨_, _, p', pair⟩ := now
  let HU₁ := HU.absorb w.formula adm ok pos can
  let HW₁ := HW.absorb v.formula admW okW posW canW
  have firstStep := (HW.storeSegment v.formula admW okW posW canW).earlier
  have step : R.intervalSpanSel fr V.earlier HW₁.endpoint τ pw order accuracy (C.boundary t) 1 [] :=
    stores.span
  obtain ⟨count, formula⟩ := Instruction.width_slot same NU floor.power
  rw [← formula] at read
  have two : 2 ≤ readingBudget pw B used := by have := readingBudget.ge pw B used; omega
  have late : J.d < dU + 1 := Nat.lt_succ_of_le old.d_le
  obtain ⟨Y', B', H', tail, time', σ, following, agree, endSlot, span, final⟩ :=
    assignedAtSel.fresh_span (step := firstStep) (g := Replacement.widthEquation (dW + 1) NW MW KW floor.power)
      calculus HU₁ HW₁ next.symm enter swap read (.inr ⟨floor.power, rfl, rfl⟩) pair step two late writer
  let newFloor : ThicknessFloor (dW + 1) NW MW KW := ⟨v, floor.power, floor.positive⟩
  let target : Change MW KW := .thickness bW u newFloor
  have expanded : H'.endpoint.instructions ++
      [.solve (Fin.append bW u) (0 : Space 1) (fun _ => Fin.last (dW + 1 + 1))] =
      HW.endpoint.instructions ++ target.instructions := by
    have wrote : HW₁.endpoint.instructions = HW.endpoint.instructions ++ [.absorb v.formula] :=
      HW.absorb_instructions v.formula admW okW posW canW
    rw [following, wrote]
    simp only [target, newFloor, Change.instructions, Replacement.thickness, Replacement.withFresh,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hm : MW = I.m := V.sameFlag.symm
  have hk : KW = I.k := V.sameFree.symm
  obtain ⟨γ, link, shaped, head, structural⟩ := Change.cast_width hm hk bW u newFloor
  have active : (target.cast hm hk).shape.isSome := by
    unfold target
    rw [shaped]
    rfl
  have shape : List.Forall₂ Shape.lifted c.shape.toList (target.cast hm hk).shape.toList :=
    form.paired (link.trans (equal.trans exponent)) shaped
  have length : c.instructions.length = 4 + 1 := by rw [steps]; rfl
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
  have noExtra : c.extraProfiles R.mode.baseValue = [] := by
    rcases form with eq | ⟨_, eq, _⟩ <;> rw [Change.extraProfiles, eq] <;> rfl
  refine assignedPrefixSel.finish_span (s := 4) (target := target) (proj := proj) (used := used)
    calculus hc form.active length enough fit ref ord lift paired tests pre H' tail V.sameFree extend
    endSlot (by rw [noExtra]; exact span) last expanded rfl active shape (by intro t h; cases h; trivial)
    (V.valid_floor bW u newFloor v HEq.rfl reg) final ?_
  intro P F later
  rw [before]
  intro ν unit factor
  have firstOld : c.instructions.head? = some (.absorb w.formula) := by
    rw [same, steps]
    rfl
  obtain ⟨rfl, rfl⟩ := Change.factor_unique w firstOld factor
  exact ⟨p, v.exponent, v.unit, prev.row.2.2.1, equal,
    Change.factor_of_width _ v head structural, relative F later⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.floor_finish
