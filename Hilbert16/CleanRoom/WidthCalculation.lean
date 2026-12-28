import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CarriedCalls
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.MultiplierCalculation
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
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
import Hilbert16.CleanRoom.WidthReassemble
import Hilbert16.CleanRoom.WidthRelativeBalls
import Hilbert16.Retest.PrefixSupport
/-! # The width as a computed scalar in a replacement

Choose the comparison depth from the old multiplier
and the two charged powers. Store the replayed width
on the preceding chart. The relative test uses precisely
this width, including its whole corrected multiplier.
Source: `05-elimination.tex:264–281,283–317,439–493`. -/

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

private theorem width_cast {l m n s : ℕ} (a : l = m) (b : m = n) (c : n = s)
    {ν : Space s} {γ : Space l} (same : HEq ν γ) :
    ν = ((γ ∘ Fin.cast a.symm) ∘ Fin.cast b.symm) ∘ Fin.cast c.symm := by
  subst m n s
  exact eq_of_heq same

set_option maxHeartbeats 4800000 in
theorem width_calculation (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (w : StageWidth q.before) (reg : w.Regular q.before)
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
      ∃ (v : StageWidth E), v.Regular E ∧ R.coveredFormula v.formula ∧
        R.carriesCalls h w.formula v.formula ∧ HEq v.exponent w.exponent ∧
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
  obtain ⟨mid, step⟩ := multiplier_calculation calculus moderate low index mem w reg store width
    pw order accuracy o a ho ha basic (by omega)
  let need := o + 1 + leafAccuracy (B + B) o a
  refine ⟨max small (max mid need), le_max_left _ _, ?_⟩
  intro E h dim p old after proj time slot budget depth full prev
  have units := (R.reference_scale calculus).1
  have low' (ν) (bound : ν ∈ Factors.inventory J.F J.instructions C.changes) :
      ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤ monomialValue J.field ν (R.hit i) := by
    filter_upwards [units, low ν bound] with i hi hb
    exact (pow_le_pow_of_le_one hi.1.le hi.2 (Nat.le_add_right _ _)).trans hb
  obtain ⟨g, ⟨adm, charged, calls⟩, compare, uses⟩ := step (by omega) prev
  obtain ⟨ν, G, equal, strict, marked, cost, none, corr, factor, correct⟩ :=
    prev.width_correction calculus moderate low' w.exponent w.strict width basic ho large paid pay
      ((le_max_right _ _).trans ((le_max_right _ _).trans full))
  let v : StageWidth E := ⟨ν, strict, g.mul G⟩
  have test := prev.row.test_inputs prev.power
  have reg' : v.Regular E :=
    compare.regular_width calculus prev.equation test reg adm strict corr (by omega)
  have both : R.bothEstimates h dim p pw (B + B) o a 0 (w.current q.before) (v.current E) :=
    compare.width_product calculus prev.equation test factor
  have paidWidth : R.coveredFormula v.formula :=
    (charged.mul cost).mul (.monomial marked)
  have carried : R.carriesCalls h w.formula v.formula := by
    intro thick clock actual strictClock
    simp only [v, Width.formula, PacketFormula.calls, none, List.append_nil]
    exact calls thick clock actual strictClock
  refine ⟨v, reg', paidWidth, carried, equal, ?_, ?_, ?_⟩
  · intro l t fit
    exact both.weaken calculus prev.equation test (by unfold o; omega) (by unfold a; omega) le_rfl
  · intro Z V next
    have hm := h.current.choose.symm
    have same := prev.stored.choose
    exact relative_width calculus prev.equation test prev.inside same hm.symm
      (moderate.2.2 _ width) (low' _ width) reg'
      (width_cast old.current.choose same hm equal) pay
      (both.weaken calculus prev.equation test ho le_rfl le_rfl) V next
  · intro Z V next τ agree
    exact (uses V next τ agree).width w.strict (correct V next)

#print axioms width_calculation

end Hilbert16.CleanRoom.LiftRequest
