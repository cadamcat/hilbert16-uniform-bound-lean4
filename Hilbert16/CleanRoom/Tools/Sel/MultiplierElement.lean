import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.MultiplierCharge
import Hilbert16.CleanRoom.MultiplierElement
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredNumerator
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.InverseElement
import Hilbert16.CleanRoom.Tools.Sel.InverseProduct
import Hilbert16.CleanRoom.Tools.Sel.MatchLeaves
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.NumeratorProduct
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.WholeCalculation
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.UnitComparison
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # Evaluation of every exponent of a width multiplier, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–317,451–462`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a B budget depth cnt j N : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time slot : ℕ → ℕ}
  {q : Position source (D.n + D.k)}
  {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before} {after : q.before.Earlier D}
  {proj : CommonInputs J I 1} {γs : Fin cnt → Space q.before.m}

private theorem numerator_cast {l m n k : ℕ} (a : l = m) (b : m = n) (c : k = n)
    (γ : Space l) (ν : Space m) (eq : ν = γ ∘ Fin.cast a.symm) :
    HEq ((ν ∘ Fin.cast b.symm) ∘ Fin.cast c) γ := by
  subst m n k
  subst ν
  exact HEq.rfl

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 6000000 in

theorem comparedAtSel.multiplier_element (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs)
    (hm : I.m = E.m) (inside : R.interiorPowersSel fr h dim pw)
    (equation : R.openingEquation h time) (power : 1 ≤ pw) (one : 1 ≤ o)
    (ho : order ≤ o) (ha : accuracy ≤ a) (large : pw < a) (paid : B + B + 4 < a)
    (stored : R.storedReverse h depth C.reverseExponents.get)
    (saved : R.storedProduct h depth C.reverseExponents.get)
    (enough : o + 1 + leafAccuracy (B + B) o (termAccuracy B o a) ≤ budget)
    (hd : o + leafAccuracy (B + B) o (termAccuracy B o a) ≤ depth)
    (prior : R.ordinaryInputJets h old p proj (B + B + 4) (o + 1)
      (leafAccuracy (B + B) o (termAccuracy B o a)))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (unit : q.before.Expression) (γ : Space q.before.m)
    (store : q.instruction = .absorb (.mul unit (.monomial γ)))
    (strict : 0 < exponentOfCoordinates q.before.m γ)
    (width : γ ∘ Fin.cast old.current.choose.symm ∈ Factors.inventory J.F J.instructions C.changes)
    (δ : Space q.before.m) (seen : δ ∈ (unit.exposed q.before.instructions).exponents) :
    R.evaluatesSel fr h dim p slot pw (B + B) order accuracy o a (termLoss B o + termLoss B o)
      (.monomial δ) ((unit.exposed q.before.instructions).widthMarks γ δ) := by
  classical
  have same := old.current.choose
  have test := row.test_inputs power
  have units := (R.reference_scale calculus).1
  have le : a ≤ termAccuracy B o a := by unfold termAccuracy; omega
  have loss : termLoss B o ≤ termLoss B o + termLoss B o := Nat.le_add_right _ _
  rcases lt_or_ge (exponentOfCoordinates q.before.m δ) 0 with neg | pos
  case inr =>
    rw [PacketFormula.widthMarks_whole strict pos]
    obtain ⟨i, eq⟩ := Segment.reverse_multiplier index mem same unit γ store δ (.inl seen) pos
    have result := row.whole_leaf (order := order) (accuracy := accuracy) (slot := slot)
      calculus inside equation power one (large.trans_le le) (paid.trans_le le)
      stored enough hd prior same i (C.reverse_nonnegative i)
    have value : C.reverseExponents.get i ∘ Fin.cast same = δ := by
      funext l
      simp only [eq, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [value] at result
    exact result.weaken calculus equation test le_rfl le loss
  have inverted := row.inverse_element (q := q) calculus hm inside equation power one ho
    (ha.trans le) (large.trans_le le) stored saved enough hd prior
  have extraLow (ν) (bound : ν ∈ Factors.inventory J.F J.instructions C.changes) :
      ∀ᶠ i in atTop, R.referenceTransverse i ^ (B + B) ≤ monomialValue J.field ν (R.hit i) := by
    filter_upwards [units, low ν bound] with i hi hb
    exact (pow_le_pow_of_le_one hi.1.le hi.2 (Nat.le_add_right _ _)).trans hb
  have pos := exponent_nonnegative_cast same γ strict.le
  obtain ⟨l, hl⟩ := Segment.reverse_charged pos width
  have eq' : C.reverseExponents.get l = -((-γ) ∘ Fin.cast same.symm) := by
    funext i
    rw [hl]
    simp only [Function.comp_apply, Pi.neg_apply, neg_neg]
  have member : C.reverseExponents.get l ∈ Factors.inventory J.F J.instructions C.changes :=
    hl.symm ▸ width
  obtain ⟨μ, H, second⟩ := inverted (-γ) l eq' (moderate.2.2 _ member)
    (inSpan.old R member) (extraLow _ member)
  have size := (hm.symm.trans stored.choose.symm).trans same.symm
  unfold PacketFormula.widthMarks
  split
  · next both =>
    have net := Segment.reverse_divisor mem same _ store (δ + γ)
      (PacketFormula.width_lifted (u := unit.exposed q.before.instructions) both.1) both.2
    obtain ⟨i, eq, charge⟩ := net
    obtain ⟨ν, G, first⟩ := inverted (δ + γ) i eq (moderate.2.2 _ charge)
      (inSpan.old R charge) (extraLow _ charge)
    exact inverseElementSel.product calculus equation test size neg ho ha first second
  · next notBoth =>
    rcases List.mem_append.mp seen with outer | inner
    · have nn := le_of_not_gt (fun h => notBoth ⟨outer, h⟩)
      have lifted := PacketFormula.width_lifted (u := unit.exposed q.before.instructions)
        (γ := γ) outer
      obtain ⟨i, eq⟩ := Segment.reverse_whole index mem same _ store (δ + γ) (.inr lifted) nn
      obtain ⟨t, ht, charge, _⟩ := multiplier_charge units low index mem same unit γ store
        width δ (List.mem_append_left _ outer) neg
      have net : Factors.moderate (C.reverseExponents.get i)
          (fun s => J.field.scale (R.hit s)) R.referenceTransverse := by
        rw [ht] at charge
        have both := charge.neg.add (moderate.2.2 _ width) (units.mono fun _ h => h.1.le)
        rw [neg_neg] at both
        rw [eq]
        exact both
      obtain ⟨j, idx, near⟩ := row.whole_pair calculus inside equation power one
        (large.trans_le le) (paid.trans_le le) stored enough hd prior same i (C.reverse_nonnegative i)
      have read : C.reverseExponents.get i ∘ Fin.cast same = δ + γ := by
        funext x
        simp only [eq, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
      rw [read] at near
      have top := stored.numerator calculus equation (by omega) stored.choose i net idx
      have equal := numerator_cast same stored.choose h.current.choose (δ + γ) _ eq
      exact inverseElementSel.numerator calculus equation test size neg ho ha j equal top near second
    · obtain ⟨i, eq, charge⟩ := Segment.reverse_divisor mem same _ store δ
        (PacketFormula.width_exponents.mpr (Or.inr inner)) neg
      obtain ⟨ν, G, _, testG, cost, ⟨charged, calls⟩, estimates, through⟩ := inverted δ i eq
        (moderate.2.2 _ charge) (inSpan.old R charge) (extraLow _ charge)
      exact ⟨.mul G (.monomial ν), ⟨⟨testG.formed, trivial⟩, charged.mul (.monomial cost.covered),
        carriesCalls.monomial (by simp only [PacketFormula.calls, calls, List.nil_append])⟩,
        estimates.weaken calculus equation test le_rfl le loss,
        fun F remain _ _ => matchedFormulaSel.inverted (through F remain)⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.multiplier_element
