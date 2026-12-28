import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogOperand
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RegularFactorRoom
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthCorrection
import Hilbert16.CleanRoom.WidthRelativeBalls
import Hilbert16.Retest.PrefixSupport
/-! # The width comparison for a paired promotion

The log remainder of the new promotion is obtained by
inserting zero coefficients. Multiply its correction by
the replay of the preceding one before applying the
relative estimate on the ordinary and independent rooms.
Source: `05-elimination.tex:103–115,283–317,439–493`. -/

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

private theorem regular_log_product {E : Endpoint source}
    {ν : Space E.m} (strict : 0 < exponentOfCoordinates E.m ν)
    (c : ℝ) (a : Space E.n) {G : E.Expression} (good : Correction E (some G)) :
    Width.Regular E ⟨ν, strict, .mul (.logUnit c a) G⟩ := by
  let v : StageWidth E := ⟨ν, strict, .logUnit c a⟩
  have prior := Width.regular_of_log E v (.inr ⟨c, a, rfl⟩)
  obtain ⟨d, hd, limit⟩ := prior.2.2
  have next := limit.mul good.tendsto_one
  rw [mul_one] at next
  exact ⟨⟨prior.1, good.formed⟩, prior.2.1.mul (good.regular _ strict).2.1, d, hd, next⟩

private theorem log_width_cast {l m n s : ℕ} (a : l = m) (b : m = n) (c : n = s)
    {ν : Space s} {γ : Space l} (same : HEq ν γ) :
    ν = ((γ ∘ Fin.cast a.symm) ∘ Fin.cast b.symm) ∘ Fin.cast c.symm := by
  subst m n s
  exact eq_of_heq same

set_option maxHeartbeats 4800000 in
theorem log_width_calculation (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N)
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
    (pw order accuracy small : ℕ) :
    ∃ required ≥ small, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1}
        {time slot : ℕ → ℕ} {budget depth : ℕ},
      required ≤ budget →
      R.assignedAt h dim old after p proj time slot pw (B + B) budget depth →
      ∃ (v : StageWidth E) (g : E.Expression), v.Regular E ∧ R.coveredFormula v.formula ∧
        R.carriesPromotion h w.formula v.formula (PacketFormula.pad p.ordinary u) ∧ HEq v.exponent w.exponent ∧
        v.unit = .mul (.logUnit c (PacketFormula.pad p.ordinary u)) g ∧ Correction E (some g) ∧
        R.pairedValues h dim p pw (B + B) small (w.current q.before) (v.current E) ∧
        (∀ {Z : Endpoint source} (V : Segment X I Z), R.continuation V E pw →
          R.relative V p R.ambientReferenceTransverse pw order accuracy
            (w.current q.before) v.exponent v.unit) ∧
        ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuation V E pw →
          ∀ τ : ℕ → ℕ, (∀ i ≤ q.before.d, τ i = slot i) →
            R.matchedFormula V τ pw order accuracy p w.formula v.formula
              {γ | γ ∈ (w.formula.exposed q.before.instructions).exponents ∧
                exponentOfCoordinates q.before.m γ < 0} := by
  let o := max 1 (max small order)
  let a := max (max small (pw + 1)) (max (B + B + 5) (widthAccuracy (B + B) order accuracy))
  have basic : 1 ≤ o := le_max_left _ _
  have ho : order ≤ o := (le_max_right _ _).trans (le_max_right _ _)
  have pay : widthAccuracy (B + B) order accuracy ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have ha : accuracy ≤ a := by unfold widthAccuracy at pay; omega
  have large : pw < a := by unfold a; omega
  have paid : B + B + 4 < a := by unfold a; omega
  obtain ⟨mid, step⟩ := log_operand calculus moderate low index mem w c u prior oldUnit form store width
    pw order accuracy o a ho ha basic (by omega)
  let need := o + 1 + leafAccuracy (B + B) o a
  refine ⟨max small (max mid need), le_max_left _ _, ?_⟩
  intro E h dim p old after proj time slot budget depth full prev
  have units := (R.reference_scale calculus).1
  have low' (ν) (bound : ν ∈ Factors.inventory J.F J.instructions C.changes) :
      ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤ monomialValue J.field ν (R.hit i) := by
    filter_upwards [units, low ν bound] with i hi hb
    exact (pow_le_pow_of_le_one hi.1.le hi.2 (Nat.le_add_right _ _)).trans hb
  obtain ⟨ν, G, equal, strict, marked, cost, none, corr, factor, correct⟩ :=
    prev.width_correction calculus moderate low' w.exponent w.strict width basic ho large paid pay
      ((le_max_right _ _).trans ((le_max_right _ _).trans full))
  obtain ⟨g, charged, good, calls, both, uses⟩ :=
    step (by omega) prev ν G cost none corr factor correct
  let v : StageWidth E := ⟨ν, strict, .mul (.logUnit c (PacketFormula.pad p.ordinary u)) g⟩
  have test := prev.row.test_inputs prev.power
  have reg' : v.Regular E := regular_log_product strict c _ good
  have paidWidth : R.coveredFormula v.formula :=
    (coveredFormula.mul .logUnit charged).mul (.monomial marked)
  refine ⟨v, g, reg', paidWidth, calls, equal, rfl, good, ?_, ?_, uses⟩
  · intro l t fit
    exact both.weaken calculus prev.equation test (by unfold o; omega) (by unfold a; omega) le_rfl
  · intro Z V next
    have hm := h.current.choose.symm
    have same := prev.stored.choose
    exact relative_width calculus prev.equation test prev.inside same hm.symm
      (moderate.2.2 _ width) (low' _ width) reg'
      (log_width_cast old.current.choose same hm equal) pay
      (both.weaken calculus prev.equation test ho le_rfl le_rfl) V next

#print axioms log_width_calculation

end Hilbert16.CleanRoom.LiftRequest
