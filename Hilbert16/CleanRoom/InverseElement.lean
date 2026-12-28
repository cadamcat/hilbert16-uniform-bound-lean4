import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargedOperand
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CorrectionRequest
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerDivisor
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RelativeInverted
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.TrackedRegime
/-! # Inverse monomials used in a width unit

Read an inverse from its nonnegative exponent in the
initial reverse list. The correction, both comparisons
and the actual operand at every continuation use the
same computed scalar.
Source: `05-elimination.tex:264–281,283–317,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a B budget depth cnt : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {q : Position source (D.n + D.k)}
  {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before} {after : q.before.Earlier D}
  {proj : CommonInputs J I 1} {γs : Fin cnt → Space q.before.m}

def inverseElement (R : LiftRequest X I L)
    (h : I.Earlier E) (dim : I.k = E.k) (p : CommonInputs U E R.mode.fresh)
    (pw B order accuracy o a loss : ℕ) (γ : Space U.m) (δ : Space E.m) (G : E.Expression) : Prop :=
  HEq δ γ ∧ Correction E (some G) ∧ R.generatedFactor δ ∧ (R.coveredFormula G ∧ G.calls = []) ∧
  R.bothEstimates h dim p pw B o a loss (U.history.value (.monomial γ))
    (E.history.value (G.mul (.monomial δ))) ∧
  ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuation V E pw →
    R.corrects V R.ambientReferenceTransverse pw order accuracy p γ δ G

set_option maxHeartbeats 2300000 in
theorem comparedAt.inverse_element (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (hm : I.m = E.m) (inside : R.interiorPowers h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (ho : order ≤ o) (ha : accuracy ≤ a) (large : pw < a)
    (stored : R.storedReverse h depth C.reverseExponents.get)
    (saved : R.storedProduct h depth C.reverseExponents.get)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) (hd : o + leafAccuracy B o a ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + 4) (o + 1) (leafAccuracy B o a))
    (γ : Space q.before.m) (i : Fin C.reverseExponents.length)
    (eq : C.reverseExponents.get i = -(γ ∘ Fin.cast old.current.choose.symm))
    (moderate : Factors.moderate (C.reverseExponents.get i) (fun j => J.field.scale (R.hit j))
      R.referenceTransverse)
    (support : R.inSpan (C.reverseExponents.get i))
    (low : ∀ᶠ j in atTop, R.referenceTransverse j ^ B ≤ monomialValue J.field
      (C.reverseExponents.get i) (R.hit j)) :
    ∃ (δ : Space E.m) (G : E.Expression),
      R.inverseElement h dim p pw B order accuracy o a ((B + 5) * (o + 1)) γ δ G := by
  have covers := leafAccuracy.covers (B := B) (o := o) large
  obtain ⟨δ, G, equal, cost, paid, calls, test, _, _, cmp, grow, _, jets, through⟩ :=
    row.computed_inverse (accuracy := a) calculus hm inside equation power one
      stored saved (by omega) (by omega) (prior.charged calculus equation) γ i eq moderate support low
  have args := row.test_inputs power
  have le : (B + 4) * (o + 1) ≤ (B + 5) * (o + 1) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨δ, G, equal, test, cost, ⟨paid, calls⟩,
    ⟨⟨cmp, grow.of_le le_rfl le args.2.2.2.1⟩, jets hd prior⟩, ?_⟩
  intro Z V next
  obtain ⟨⟨_, ordered⟩, tail, W, hk, init, start, stable⟩ := next
  exact (through V hk ordered.1 init start tail stable).1.weaken calculus equation args ho ha

#print axioms comparedAt.inverse_element

end Hilbert16.CleanRoom.LiftRequest
