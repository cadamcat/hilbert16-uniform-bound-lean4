import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.ChargedOperand
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PairedDivisor
import Hilbert16.CleanRoom.PowerDivisor
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PairedDivisor
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # Replay of a negative exponent at its actual position, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,439–493,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw order budget accuracy cnt depth B a N : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {q : Position source (D.n + D.k)}
  {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before} {after : q.before.Earlier D}
  {proj : CommonInputs J I 1} {γs : Fin cnt → Space q.before.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2600000 in

theorem comparedAtSel.computed_inverse (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (hm : I.m = E.m) (inside : R.interiorPowersSel fr h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ order)
    (stored : R.storedReverse h depth C.reverseExponents.get)
    (saved : R.storedProduct h depth C.reverseExponents.get)
    (enough : order + 1 + divisorAccuracy pw B order accuracy ≤ budget)
    (hd : order + divisorAccuracy pw B order accuracy ≤ depth)
    (prior : R.ordinaryInputs h old p proj (B + 2 + (B + 2 + accuracy) + 1 + 1))
    (γ : Space q.before.m) (i : Fin C.reverseExponents.length)
    (eq : C.reverseExponents.get i = -(γ ∘ Fin.cast old.current.choose.symm))
    (moderate : Factors.moderate (C.reverseExponents.get i) (fun j => J.field.scale (R.hit j))
      R.referenceTransverse)
    (support : R.inSpan (C.reverseExponents.get i))
    (low : ∀ᶠ j in atTop, R.referenceTransverse j ^ B ≤ monomialValue J.field
      (C.reverseExponents.get i) (R.hit j)) :
    let w := R.ambientReferenceTransverse ∘ I.indexAt E h
    let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
    let u := q.before.history.value (.monomial γ)
    ∃ (δ : Space E.m) (H : E.Expression),
      let product := H.mul (.monomial δ)
      HEq δ γ ∧ R.generatedFactor δ ∧ R.coveredFormula H ∧ H.calls = [] ∧ Correction E (some H) ∧
      Stage.wellFormed E.slots E.anchors product ∧
      product.usesFactor δ H ∧
      NearIn E.anchors.point w pw cut order accuracy (fun _ => E.history.value product)
        (fun _ => u ∘ p.project) ∧
      GrowIn E.anchors.point w pw cut order ((B + 4) * (order + 1)) (fun _ => u ∘ p.project) ∧
      R.OrdinaryComparison p accuracy u (E.history.value product) ∧
      (order + (accuracy + reciprocalLoss (B + 5) order) ≤ depth →
        R.ordinaryInputJets h old p proj (B + 4) (order + 1)
          (accuracy + reciprocalLoss (B + 5) order) →
        R.ordinaryJets h p (B + 4) order accuracy ((B + 5) * (order + 1))
          u (E.history.value product)) ∧
      ∀ {O Z : Endpoint source} (V : Segment X I Z) (hk : I.k = O.k),
        V.retention = R.retention → I.Earlier O → O.Earlier E → E.Earlier Z →
        O.StableThrough Z (fun j => Fin.cast hk (V.retention.free (fr j)))
          (V.hitScale R.ambientReferenceTransverse) pw →
        R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ δ H ∧
        ∀ slot, Nonempty (R.OperandSel fr V slot R.ambientReferenceTransverse pw order accuracy p
          (.monomial γ) product) := by
  intro w cut u
  have other := old.current.choose
  have same := stored.choose
  have exactOld : -(C.reverseExponents.get i ∘ Fin.cast other) = γ := by
    funext l
    simp only [eq, Pi.neg_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, neg_neg]
  have prior' := prior.weaken calculus equation
    (by omega : B + 2 + accuracy + 1 + 1 ≤ B + 2 + (B + 2 + accuracy) + 1 + 1)
  have both := row.paired_divisor calculus hm inside equation power one stored saved same other i
    (C.reverse_nonnegative i) moderate support low enough hd prior'
  have matchExp := negative_cast same other hm (C.reverseExponents.get i)
  try dsimp only at both
  rw [exactOld] at both matchExp
  obtain ⟨H, cost, calls, test, formed, estimate, grow, ordinary, jets, through⟩ := both
  have charged : R.generatedFactor (C.reverseExponents.get i) :=
    ⟨centerCharge.of_hit rfl moderate, support⟩
  have divisor := ((charged.reindex same.symm).reindex hm.symm).neg
  refine ⟨_, H, matchExp, divisor, cost, calls, test, formed, Or.inl List.mem_cons_self, estimate, grow,
    ordinary prior, jets, ?_⟩
  intro O Z V hk sameRet init start tail stable
  have correct := through V hk sameRet init start tail stable
  exact ⟨correct, fun _ => ⟨.corrected correct⟩⟩

set_option maxHeartbeats 2600000 in

theorem comparedAtSel.charged_operand (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (hm : I.m = E.m) (inside : R.interiorPowersSel fr h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ order)
    (stored : R.storedReverse h depth C.reverseExponents.get)
    (saved : R.storedProduct h depth C.reverseExponents.get)
    (enough : order + 1 + divisorAccuracy pw B order accuracy ≤ budget)
    (hd : order + divisorAccuracy pw B order accuracy ≤ depth)
    (prior : R.ordinaryInputs h old p proj (B + 2 + (B + 2 + accuracy) + 1 + 1))
    (mem : q ∈ C.interval a) (f : q.before.Expression) (store : q.instruction = .absorb f)
    (γ : Space q.before.m) (seen : γ ∈ (f.exposed q.before.instructions).exponents)
    (neg : exponentOfCoordinates q.before.m γ < 0) :
    let w := R.ambientReferenceTransverse ∘ I.indexAt E h
    let cut := frozenSlice (fun j => Fin.cast dim (R.retention.free (fr j))) E.anchors.point
    let u := q.before.history.value (.monomial γ)
    ∃ (δ : Space E.m) (H : E.Expression),
      let product := H.mul (.monomial δ)
      HEq δ γ ∧ R.generatedFactor δ ∧ R.coveredFormula H ∧ H.calls = [] ∧ Correction E (some H) ∧
      Stage.wellFormed E.slots E.anchors product ∧
      product.usesFactor δ H ∧
      NearIn E.anchors.point w pw cut order accuracy (fun _ => E.history.value product)
        (fun _ => u ∘ p.project) ∧
      GrowIn E.anchors.point w pw cut order ((B + 4) * (order + 1)) (fun _ => u ∘ p.project) ∧
      R.OrdinaryComparison p accuracy u (E.history.value product) ∧
      (order + (accuracy + reciprocalLoss (B + 5) order) ≤ depth →
        R.ordinaryInputJets h old p proj (B + 4) (order + 1)
          (accuracy + reciprocalLoss (B + 5) order) →
        R.ordinaryJets h p (B + 4) order accuracy ((B + 5) * (order + 1))
          u (E.history.value product)) ∧
      ∀ {O Z : Endpoint source} (V : Segment X I Z) (hk : I.k = O.k),
        V.retention = R.retention → I.Earlier O → O.Earlier E → E.Earlier Z →
        O.StableThrough Z (fun j => Fin.cast hk (V.retention.free (fr j)))
          (V.hitScale R.ambientReferenceTransverse) pw →
        R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ δ H ∧
        ∀ slot, Nonempty (R.OperandSel fr V slot R.ambientReferenceTransverse pw order accuracy p
          (.monomial γ) product) := by
  obtain ⟨i, eq, charged⟩ := Segment.reverse_divisor mem old.current.choose f store γ seen neg
  exact row.computed_inverse calculus hm inside equation power one stored saved enough hd prior γ i eq
    (moderate.2.2 _ charged) (inSpan.old R charged) (low _ charged)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.computed_inverse
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.charged_operand
