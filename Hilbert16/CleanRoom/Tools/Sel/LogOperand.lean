import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogOperand
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogQuotient
import Hilbert16.CleanRoom.LogTerms
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RegularFactorRoom
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CorrectionGerm
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.LogComparison
import Hilbert16.CleanRoom.Tools.Sel.LogTransport
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MultiplierCalculation
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.RepeatedWidth
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.WidthReassemble
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # The whole multiplier of a promotion, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:103–115,264–281,283–317,439–493`.  -/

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

private theorem no_inverse {d : ℕ} (ps : List Instruction) (c : ℝ) (u : Space n) (γ : Space m)
    (strict : 0 < exponentOfCoordinates m γ) :
    {δ | δ ∈ (((PacketFormula.logUnit (d := d) (k := k) c u).mul (.monomial γ)).exposed ps).exponents ∧
        exponentOfCoordinates m δ < 0} = (∅ : Set (Space m)) := by
  apply Set.eq_empty_of_forall_notMem
  rintro δ ⟨mem, neg⟩
  change δ ∈ ((PacketFormula.logUnit (d := d) (k := k) c u).mul (.monomial γ)).exponents at mem
  rcases PacketFormula.width_exponents.mp mem with ⟨β, outer, rfl⟩ | inner
  · have zero : β = 0 := List.mem_singleton.mp outer
    rw [zero, zero_add] at neg
    exact strict.not_ge neg.le
  · rw [PacketFormula.log_inner (d := d) (k := k) c u _ inner, exponentOfCoordinates_zero] at neg
    exact lt_irrefl _ neg

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4800000 in

theorem log_operand_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (w : StageWidth q.before) (c : ℝ) (u : Space q.before.n)
    (prior : Option q.before.Expression) (oldUnit : Correction q.before prior)
    (form : w.unit = (Width.corrected
      (⟨w.exponent, w.strict, .logUnit c u⟩ : StageWidth q.before) prior).unit)
    (store : q.instruction = .absorb w.formula)
    (width : w.exponent ∘ Fin.cast (Segment.interval_path mem).2.2.current.choose.symm ∈
      Factors.inventory J.F J.instructions C.changes)
    (pw order accuracy o a : ℕ) (ho : order ≤ o) (ha : accuracy ≤ a)
    (one : 1 ≤ o) (two : 2 ≤ a) :
    ∃ required : ℕ, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1}
        {time slot : ℕ → ℕ} {budget depth : ℕ},
      required ≤ budget →
      R.assignedAtSel fr h dim old after p proj time slot pw (B + B) budget depth →
      ∀ (ν : Space E.m) (G : E.Expression), R.coveredFormula G → G.calls = [] → Correction E (some G) →
        R.bothEstimatesSel fr h dim p pw (B + B) o a 0 (q.before.history.value (.monomial w.exponent))
          (E.history.value (G.mul (.monomial ν))) →
        (∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
          R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p w.exponent ν G) →
        ∃ g : E.Expression, R.coveredFormula g ∧ Correction E (some g) ∧
          let log : E.Expression := .logUnit c (PacketFormula.pad p.ordinary u)
          let f := (log.mul g).mul (.monomial ν)
          R.carriesPromotion h w.formula f (PacketFormula.pad p.ordinary u) ∧
          R.bothEstimatesSel fr h dim p pw (B + B) o a 0 (w.current q.before) (E.history.value f) ∧
          ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
            ∀ τ : ℕ → ℕ, (∀ i ≤ q.before.d, τ i = slot i) →
              R.matchedFormulaSel fr V τ pw order accuracy p w.formula f
                {γ | γ ∈ (w.formula.exposed q.before.instructions).exponents ∧
                  exponentOfCoordinates q.before.m γ < 0} := by
  cases prior with
  | none =>
    refine ⟨0, ?_⟩
    intro E h dim p old after proj time slot budget depth _ prev ν G cost none good factor corrected
    have test := prev.row.test_inputs prev.power
    obtain ⟨validLog, pair, uses⟩ := log_comparison_sel (B := B + B) calculus prev.equation test c u
      (by omega : 1 ≤ a) ho ha
    have good' := CommonInputs.quotient_correction calculus validLog good
    have cost' := (p.quotient_covered (R := R) c u).mul cost
    refine ⟨(p.logQuotient c u).mul G, cost', good', ?_⟩
    dsimp only [Width.current, Width.formula]
    change w.unit = .logUnit c u at form
    rw [form, no_inverse _ _ _ _ w.strict]
    exact ⟨log_tuple_sel calculus test validLog none,
      pair.width_product calculus prev.equation test (factor.with_quotient c u),
      fun V next τ _ => (uses V next τ).width w.strict ((corrected V next).with_quotient good')⟩
  | some f =>
    change w.unit = .mul (.logUnit c u) f at form
    have reg := oldUnit.regular w.exponent w.strict
    obtain ⟨need, step⟩ := multiplier_part_sel (fr := fr) calculus moderate low index mem w f reg.1 reg.2.1
      (fun S covered => by rw [form]; exact covered.log_mul _ _ _) store width
      pw order accuracy o a ho ha one (by omega)
    refine ⟨need, ?_⟩
    intro E h dim p old after proj time slot budget depth enough prev ν G cost none good factor corrected
    have test := prev.row.test_inputs prev.power
    obtain ⟨validLog, pair, uses⟩ := log_comparison_sel (B := B + B) calculus prev.equation test c u
      (by omega : 1 ≤ a) ho ha
    obtain ⟨g, ⟨valid, charged, calls⟩, both, matched_sel⟩ := step enough prev
    have near := (both.weaken calculus prev.equation test le_rfl two le_rfl).values
      (accuracy := 1) calculus prev.equation test
    have keeps := near.correction_sel calculus test le_rfl prev.equation oldUnit valid
    have good' := CommonInputs.quotient_correction calculus validLog good
    have cost' := (p.quotient_covered (R := R) c u).mul cost
    refine ⟨g.mul ((p.logQuotient c u).mul G), charged.mul cost', keeps.mul calculus good', ?_⟩
    dsimp only [Width.current, Width.formula]
    refine ⟨?_, ?_, ?_⟩
    · rw [form]
      exact repeated_tuple_sel calculus test validLog none calls
    · rw [form]
      exact pair.repeated_width calculus prev.equation test both (factor.with_quotient c u)
    · intro Z V next τ agree
      have actual := (uses V next τ).repeated_width (matched_sel V next τ agree)
        (PacketFormula.log_separated _ _ _) w.strict ((corrected V next).with_quotient good')
      have read : w.formula = .mul (.mul (.logUnit c u) f) (.monomial w.exponent) := by
        rw [Width.formula, form]
      rw [← read] at actual
      exact actual

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.log_operand_sel
