import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BaseCalculation
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.ChargedCalculation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlanBudget
import Hilbert16.CleanRoom.PositionPlan
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WholeCalculation
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The finite replay of a formula at its position

The old instruction and its actual preceding chart determine
the finite calculation. Its required input order and losses
are fixed before choosing the Taylor depth. Each exponent is
read from the opening list, with every divisor paid from the
old charges. Only the assigned readings of previous stores
are needed from the preceding steps.
Source: `05-elimination.tex:264–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B j N : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {q : Position source (D.n + D.k)}

theorem Endpoint.positive_store (mem : q ∈ D.path) (f : q.before.Expression)
    (store : q.instruction = .absorb f) :
    Stage.wellFormed q.before.slots q.before.anchors f ∧
    ∃ ok : (q.before.history.packet f).isSome, ((q.before.history.packet f).get ok).Positive := by
  have wrote : q.instruction.writesSlot = some (q.before.d + 1) := by rw [store]; rfl
  obtain ⟨_, _, g, eq, valid, ok, pos⟩ := D.write_at_position q mem _ wrote
  obtain rfl : f = g := by rw [store] at eq; cases eq; rfl
  exact ⟨valid, ok, pos⟩

namespace LiftRequest

set_option maxHeartbeats 3200000 in
theorem position_calculation (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N)
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (f : q.before.Expression) (store : q.instruction = .absorb f)
    (pw order accuracy o : ℕ) (power : 1 ≤ pw) (ho : order ≤ o) (one : 1 ≤ o) :
    ∃ height ≥ o, ∃ loss cost : ℕ, ∀ a ≥ accuracy, 1 ≤ a →
      ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1}
        {cnt budget depth : ℕ} {γs : Fin cnt → Space q.before.m} {slot : ℕ → ℕ},
        R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γs →
        I.m = E.m → R.interiorPowers h dim pw → R.openingEquation h time →
        R.storedReverse h depth C.reverseExponents.get →
        R.storedProduct h depth C.reverseExponents.get →
        ∀ a' ≥ a + cost, pw < a' → B + 4 < a' →
        height + 1 + leafAccuracy B height a' ≤ budget →
        height + leafAccuracy B height a' ≤ depth →
        R.ordinaryInputJets h old p proj (B + 4) (height + 1) (leafAccuracy B height a') →
        (∀ l ≤ J.d, slot l = I.d + 1 + l) →
        (∀ i : Fin (q.before.d + 1), J.d < i.val →
          ∃ l : Fin (E.d + 1), slot i.val = l.val ∧
            R.bothEstimates h dim p pw B height a' 0 (q.before.slots i).value (E.slots l).value) →
        R.evaluates h dim p slot pw B order accuracy o a loss f
          {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
            exponentOfCoordinates q.before.m γ < 0} := by
  obtain ⟨path, _, earlier⟩ := Segment.interval_path mem
  have valid := (Endpoint.positive_store path f store).1
  have same := earlier.current.choose
  obtain ⟨S, plan, cover, paid⟩ := Segment.plan_at index mem same f store
  obtain ⟨height, high, next⟩ := R.request_of_plan pw B order accuracy plan o ho
  obtain ⟨loss, cost, step⟩ := next ((B + 5) * (height + 1))
  refine ⟨height, high, loss, cost, ?_⟩
  intro a ha positive E h dim time p old after proj cnt budget depth γs slot row hm inside equation
    stored saved a' room large reserve enough hd prior initial previous
  have test := row.test_inputs power
  have leaves : ∀ γ ∈ S, R.evaluates h dim p slot pw B order accuracy height a'
      ((B + 5) * (height + 1)) (.monomial γ) {γ} := by
    intro γ hγ
    rcases lt_or_ge (exponentOfCoordinates q.before.m γ) 0 with neg | pos
    · exact row.negative_leaf calculus moderate low hm inside equation power (one.trans high)
        (ho.trans high) (by omega) large stored saved enough hd prior mem f store γ (cover.1 γ hγ) neg
    · obtain ⟨i, eq⟩ := (paid γ hγ).1 pos
      have read := row.whole_leaf (order := order) (accuracy := accuracy) (slot := slot)
        calculus inside equation power (one.trans high) large reserve stored enough hd prior
        same i (C.reverse_nonnegative i)
      have value : C.reverseExponents.get i ∘ Fin.cast same = γ := by
        funext l
        simp only [eq, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
      rw [value] at read
      exact read
  have bases : ∀ i, R.evaluates h dim p slot pw B order accuracy height a' 0 (.base i) ∅ := by
    intro i
    rcases le_or_gt i.val J.d with start | later
    · exact row.initial_leaf calculus inside equation power (one.trans high) large reserve stored
        enough hd prior i start (initial _ start)
    · obtain ⟨l, assign, twice⟩ := previous i later
      exact evaluates.base assign twice
  obtain ⟨g, legal, cmp, uses⟩ :=
    step a ha positive valid calculus equation test height le_rfl a' room (fun γ => {γ}) bases leaves
  refine ⟨g, legal, cmp, ?_⟩
  intro Z V next τ eq
  obtain ⟨op, calls, reads, factors⟩ := uses V next τ eq
  rw [factorSets.unmarked] at factors
  exact ⟨op, calls, reads, fun γ hγ neg => factors γ (cover.2 γ hγ.1 hγ.2) neg⟩

#print axioms position_calculation
end LiftRequest
#print axioms Endpoint.positive_store

end Hilbert16.CleanRoom
