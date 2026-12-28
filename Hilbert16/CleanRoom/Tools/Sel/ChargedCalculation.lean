import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargedCalculation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerDivisor
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ChargedOperand
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.CorrectionRequest
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.MatchLeaves
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PowerDivisor
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UnitComparison
import Hilbert16.Retest.PrefixSupport
/-! # The common request at a negative exponent, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–317,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a B budget depth cnt j N : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ} {slot : ℕ → ℕ}
  {q : Position source (D.n + D.k)}
  {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before} {after : q.before.Earlier D}
  {proj : CommonInputs J I 1} {γs : Fin cnt → Space q.before.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2600000 in

theorem comparedAtSel.negative_leaf (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (hm : I.m = E.m) (inside : R.interiorPowersSel fr h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (ho : order ≤ o) (ha : accuracy ≤ a) (large : pw < a)
    (stored : R.storedReverse h depth C.reverseExponents.get)
    (saved : R.storedProduct h depth C.reverseExponents.get)
    (enough : o + 1 + leafAccuracy B o a ≤ budget) (hd : o + leafAccuracy B o a ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + 4) (o + 1) (leafAccuracy B o a))
    (mem : q ∈ C.interval j) (f : q.before.Expression) (store : q.instruction = .absorb f)
    (γ : Space q.before.m) (seen : γ ∈ (f.exposed q.before.instructions).exponents)
    (neg : exponentOfCoordinates q.before.m γ < 0) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a ((B + 5) * (o + 1)) (.monomial γ) {γ} := by
  have covers := leafAccuracy.covers (B := B) (o := o) large
  obtain ⟨δ, H, _, cost, paid, calls, _, formed, _, cmp, grow, _, jets, through⟩ :=
    row.charged_operand (accuracy := a) calculus moderate low hm inside equation power one
      stored saved (by omega) (by omega) (prior.charged calculus equation) mem f store γ seen neg
  have test := row.test_inputs power
  have le : (B + 4) * (o + 1) ≤ (B + 5) * (o + 1) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨H.mul (.monomial δ), ⟨formed, paid.mul (.monomial cost.covered),
    carriesCalls.monomial (by simp only [PacketFormula.calls, calls, List.nil_append])⟩,
    ⟨⟨cmp, grow.of_le le_rfl le test.2.2.2.1⟩, jets hd prior⟩, ?_⟩
  intro Z V next τ _
  obtain ⟨⟨_, ordered⟩, tail, W, hk, init, start, stable⟩ := next
  have correct := (through V hk ordered.1 init start tail stable).1
  exact matchedFormulaSel.inverted (correct.weaken calculus equation test ho ha)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.negative_leaf
