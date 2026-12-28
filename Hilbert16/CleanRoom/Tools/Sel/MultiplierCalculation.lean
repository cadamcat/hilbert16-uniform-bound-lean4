import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.MultiplierCalculation
import Hilbert16.CleanRoom.MultiplierElement
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlanExists
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BaseCalculation
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CallMatch
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MultiplierElement
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PlanBudget
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.StorableStep
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # The finite arithmetic of the width multiplier, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–317,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r B j N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {q : Position source (D.n + D.k)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4200000 in

theorem multiplier_part_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (w : StageWidth q.before) (f : q.before.Expression)
    (adm : Stage.wellFormed q.before.slots q.before.anchors f)
    (bound : PacketFormula.BoundedNear q.before.anchors.point q.before.b (q.before.history.value f))
    (parts : ∀ S, PacketFormula.within S (f.exposed q.before.instructions).exponents →
      PacketFormula.within S (w.unit.exposed q.before.instructions).exponents)
    (store : q.instruction = .absorb w.formula)
    (width : w.exponent ∘ Fin.cast (Segment.interval_path mem).2.2.current.choose.symm ∈
      Factors.inventory J.F J.instructions C.changes)
    (pw order accuracy o a : ℕ) (ho : order ≤ o) (ha : accuracy ≤ a)
    (one : 1 ≤ o) (positive : 1 ≤ a) :
    ∃ required : ℕ, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1}
        {time slot : ℕ → ℕ} {budget depth : ℕ},
      required ≤ budget →
      R.assignedAtSel fr h dim old after p proj time slot pw (B + B) budget depth →
      R.evaluatesSel fr h dim p slot pw (B + B) order accuracy o a 0 f
        {γ | γ ∈ (w.formula.exposed q.before.instructions).exponents ∧
          exponentOfCoordinates q.before.m γ < 0} := by
  obtain ⟨S, plan, found⟩ := f.plan_exists _ q.before.named_order
  have cover := parts S found
  obtain ⟨height, high, next⟩ := R.request_of_plan_sel (fr := fr) pw (B + B) order accuracy plan o ho
  obtain ⟨loss, cost, step⟩ := next (termLoss B height + termLoss B height)
  let t := max (a + cost) (max (pw + 1) (B + B + 5))
  let t' := termAccuracy B height t
  refine ⟨height + 1 + leafAccuracy (B + B) height t', ?_⟩
  intro E h dim p old after proj time slot budget depth enough prev
  have room : a + cost ≤ t := le_max_left _ _
  have large : pw < t := by unfold t; omega
  have paid : B + B + 4 < t := by unfold t; omega
  have le : t ≤ t' := by unfold t' termAccuracy; omega
  have hd : height + leafAccuracy (B + B) height t' ≤ depth := by
    have := prev.reserve
    omega
  have test := prev.row.test_inputs prev.power
  have prior := prev.ordinary _ _ enough
  let mark := (w.unit.exposed q.before.instructions).widthMarks w.exponent
  have leaves : ∀ γ ∈ S, R.evaluatesSel fr h dim p slot pw (B + B) order accuracy height t
      (termLoss B height + termLoss B height) (.monomial γ) (mark γ) :=
    fun γ hγ => prev.row.multiplier_element (q := q) calculus moderate low h.current.choose.symm
      prev.inside prev.equation prev.power (one.trans high) (ho.trans high) (by omega)
      large paid prev.stored prev.inverse enough hd prior index mem w.unit w.exponent store w.strict width
      γ (cover.1 γ hγ)
  have bases : ∀ i, R.evaluatesSel fr h dim p slot pw (B + B) order accuracy height t 0 (.base i) ∅ := by
    intro i
    rcases le_or_gt i.val J.d with start | later
    · have value := prev.row.initial_leaf (order := order) (accuracy := accuracy) (slot := slot)
        calculus prev.inside prev.equation prev.power (one.trans high)
        (large.trans_le le) (paid.trans_le le) prev.stored enough hd prior i start (prev.assigned.1 _ start)
      exact value.weaken calculus prev.equation test le_rfl le le_rfl
    · obtain ⟨l, assign, twice⟩ := prev.assigned.2 i later
      exact evaluatesSel.base assign (twice height t (by have := leafAccuracy.ge (B + B) height t'; omega))
  obtain ⟨g, legal, cmp, uses⟩ :=
    step a ha positive adm calculus prev.equation test height le_rfl t room mark bases leaves
  obtain ⟨ok, result, _⟩ := (calculus.1 q.before).1 f adm
  have noLoss := cmp.no_loss (g := g) calculus prev.equation test adm ok (result.2.2.2 bound)
  refine ⟨g, legal, noLoss, ?_⟩
  intro Z V final τ eq
  obtain ⟨op, calls, reads, factors⟩ := uses V final τ eq
  exact ⟨op, calls, reads, fun γ hγ neg => factors γ
    (PacketFormula.width_cover w.strict cover hγ.1 hγ.2) neg⟩

set_option maxHeartbeats 4200000 in

theorem multiplier_calculation_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (w : StageWidth q.before) (reg : w.Regular q.before)
    (store : q.instruction = .absorb w.formula)
    (width : w.exponent ∘ Fin.cast (Segment.interval_path mem).2.2.current.choose.symm ∈
      Factors.inventory J.F J.instructions C.changes)
    (pw order accuracy o a : ℕ) (ho : order ≤ o) (ha : accuracy ≤ a)
    (one : 1 ≤ o) (positive : 1 ≤ a) :
    ∃ required : ℕ, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1}
        {time slot : ℕ → ℕ} {budget depth : ℕ},
      required ≤ budget →
      R.assignedAtSel fr h dim old after p proj time slot pw (B + B) budget depth →
      R.evaluatesSel fr h dim p slot pw (B + B) order accuracy o a 0 w.unit
        {γ | γ ∈ (w.formula.exposed q.before.instructions).exponents ∧
          exponentOfCoordinates q.before.m γ < 0} :=
  multiplier_part_sel (fr := fr) calculus moderate low index mem w w.unit reg.1 reg.2.1
    (fun _ x => x) store width pw order accuracy o a ho ha one positive

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.multiplier_part_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.multiplier_calculation_sel
