import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.NetWidthProduct
import Hilbert16.CleanRoom.NumeratorProduct
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.CorrectionRequest
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.InverseElement
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchLeaves
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.RelativeInverted
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.UnitComparison
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.Retest.PrefixSupport
/-! # A nonnegative numerator times the corrected inverse width, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a B loss : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time slot : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {δ γ : Space U.m}
  {ν μ : Space E.m} {H : E.Expression}

private theorem numerator_product (j : Fin (E.d + 1)) (H : E.Expression) (ν μ : Space E.m) :
    (fun x => (E.slots j).value x * E.history.value (H.mul (.monomial μ)) x) =
      E.history.value ((PacketFormula.numeratorUnit j H ν).mul (.monomial (ν + μ))) :=
  funext fun x => (PacketFormula.numerator_value j H ν μ
    (fun i => (E.slots i).value) E.field.scale x).symm

private theorem numerator_sum {m l : ℕ} (same : m = l) {ν μ : Space m} {δ γ : Space l}
    (one : HEq ν (δ + γ)) (two : HEq μ (-γ)) (neg : exponentOfCoordinates l δ < 0) :
    HEq (ν + μ) δ ∧ 0 ≤ exponentOfCoordinates m (-(ν + μ)) := by
  subst m
  rw [eq_of_heq one, eq_of_heq two, add_neg_cancel_right, negate_order]
  exact ⟨HEq.rfl, neg_nonneg.mpr neg.le⟩

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2600000 in

theorem inverseElementSel.numerator (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (same : E.m = U.m) (neg : exponentOfCoordinates U.m δ < 0)
    (ho : order ≤ o) (ha : accuracy ≤ a)
    (j : Fin (E.d + 1)) (eq : HEq ν (δ + γ))
    (top : Correction E (some ((PacketFormula.base (n := E.n) (k := E.k) j).mul (.monomial (-ν)))))
    (near : R.bothEstimatesSel fr h dim p pw B o (a + 1 + loss) 0
      (U.history.value (.monomial (δ + γ))) (E.slots j).value)
    (outer : R.inverseElementSel fr h dim p pw B order accuracy o (a + 1 + loss) loss (-γ) μ H) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a (loss + loss)
      (.monomial δ) {δ} := by
  obtain ⟨equal, nn⟩ := numerator_sum same eq outer.1 neg
  let v := PacketFormula.numeratorUnit j H ν
  have good : Correction E (some v) := top.mul calculus outer.2.1
  have oldVal : (fun x => U.history.value (.monomial (δ + γ)) x *
      U.history.value (.monomial (-γ)) x) = U.history.value (.monomial δ) := by
    funext x
    change Factors.exponential (δ + γ) (U.field.scale x) * Factors.exponential (-γ) (U.field.scale x) =
      Factors.exponential δ (U.field.scale x)
    rw [← Factors.exponential_add, add_neg_cancel_right]
  have first := near.weaken calculus equation test le_rfl le_rfl (Nat.zero_le loss)
  have last := outer.2.2.2.2.1
  have both : R.bothEstimatesSel fr h dim p pw B o (a + 1) (loss + loss) (U.history.value (.monomial δ))
      (E.history.value (v.mul (.monomial (ν + μ)))) := by
    have product := bothEstimatesSel.mul (accuracy := a + 1) (b₁ := loss) (b₂ := loss)
      (B := B) (order := o)
      (u := U.history.value (.monomial (δ + γ))) (v := (E.slots j).value)
      (f := U.history.value (.monomial (-γ))) (g := E.history.value (H.mul (.monomial μ)))
      calculus equation test (by rw [max_self]; exact first) (by rw [max_self]; exact last)
    rw [oldVal, numerator_product (E := E) j H ν μ] at product
    exact product
  refine ⟨v.mul (.monomial (ν + μ)), ⟨⟨good.formed, trivial⟩,
    coveredFormula.numerator j ν μ outer.2.2.2.1.1 outer.2.2.1.covered,
    carriesCalls.monomial (by simp only [v, PacketFormula.numeratorUnit, PacketFormula.calls, outer.2.2.2.1.2, List.nil_append])⟩,
    both.weaken calculus equation test le_rfl (Nat.le_succ _) le_rfl, ?_⟩
  intro Z V final τ _
  have corr : R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p δ (ν + μ) v := by
    have result := corrects_of_inverse_sel (γ := δ) (ν := -(ν + μ)) (G := v)
      calculus equation test good nn (by rw [neg_neg]; exact equal)
      (B := B) (order := o) (accuracy := a) (loss := loss + loss)
      (by rw [neg_neg]; exact both) V final
    rw [neg_neg] at result
    exact result.weaken calculus equation test ho ha
  exact matchedFormulaSel.inverted corr

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.inverseElementSel.numerator
