import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandFormationPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularPolynomialFormationPrecision
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticBounds
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
/-! # The source floor through a finite root expression -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial
open private polynomialOperandRate from Hilbert16.CleanRoom.Calculus.AngularPolynomialFormationPrecision

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {Z : FrameAtom C}

/-- An analytic function of the ordinary coordinates retains both
precisions of the context bounds on its actual ordinary box.
Source: `04-calculus.tex:95–109,185–209,407–432`. -/
theorem ordinaryAnalyticOperandMap_with_precision (L : OrdinaryAnalytic.Datum n b)
    (inside : ∀ x ∈ C.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain) :
    (L.operandMap C inside).EstimatesWithPrecision
      (fun _ _ source join source' join' => 1 * source ≤ source' ∧ join' = join) := by
  intro ι R O paid A E size B grows _
  obtain ⟨B', output, join, source, _, _, _, _, _, cross, cuts, background⟩ :=
    L.boundsOfBase_transport C inside ι R O paid A E B
  exact ⟨fun i => L.overlayEvaluation C inside paid (E i), B',
    ⟨(one_mul B.sourcePrecision).le.trans source.ge, join⟩,
    { lift := fun _ => rfl
      safe := output.safe_columns
      sources := output.sources
      joins := output.joins
      cross := cross
      transition := cuts
      background := background },
    fun i c => ⟨subset_rfl, fun _ _ _ => rfl⟩,
    fun Q G extension grown => L.growthOfBase C inside ι R O paid A E Q G extension grown⟩

namespace MeasuredSweptList

private theorem appendContext (law : MeasuredSweptList V near order Y)
    (finite : FiniteListLaw V near order (Fin.snoc Y Z)) (c : Fin v) (context : (Y c).core = C)
    (map : OperandMap (FrameAtom.context C) Z)
    (estimates : map.EstimatesWithPrecision (fun _ _ source join source' join' =>
      1 * source ≤ source' ∧ join' = join)) :
    MeasuredSweptList V near order (Fin.snoc Y Z) := by
  obtain ⟨f, measured⟩ : ∃ f : OperandMap (Y c) Z, f.EstimatesWithPrecision
      (fun _ _ source join source' join' => 1 * source ≤ source' ∧ join' = join) := by
    rw [atom_eq_context (Y c) context]
    exact ⟨map, @estimates⟩
  exact law.appendOperand finite f one_pos (@measured)

/-- An ordinary coordinate retains the list's source floor. -/
theorem coordinate (P : RealPacketField Tag F n b) {V : ServedChart P.core}
    {Y : Fin v → FrameAtom P.core} (law : MeasuredSweptList V near order Y)
    (c : Fin v) (context : (Y c).core = P.core) (j : Fin n) :
    MeasuredSweptList V near order (Fin.snoc Y (coordinateAtom P j)) :=
  law.appendContext (law.finite.coordinate P c context j) c context (coordinateOperandMap P j)
    (coordinateOperandMap_with_precision P j)

/-- An ordinary analytic leaf uses the original chart and its marks. -/
theorem ordinaryAnalytic (law : MeasuredSweptList V near order Y)
    (c : Fin v) (context : (Y c).core = C) (L : OrdinaryAnalytic.Datum n b)
    (inside : ∀ x ∈ C.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain) :
    MeasuredSweptList V near order (Fin.snoc Y (L.atom C inside)) :=
  law.appendContext (L.finiteListLaw law.finite c context inside) c context (L.operandMap C inside)
    (ordinaryAnalyticOperandMap_with_precision L inside)

/-- A scale monomial keeps half the source floor. -/
theorem monomial (law : MeasuredSweptList V near order Y) (c : Fin v) (γ : Space m) :
    MeasuredSweptList V near order (Fin.snoc Y (monomialAtom (Y c) γ)) :=
  law.appendOperand (law.finite.monomial c γ) (monomialOperandMap (Y c) γ)
    (show (0 : ℝ) < 1 / 2 by norm_num) (monomialOperandMap_with_precision (Y c) γ)

/-- In a polynomial the minimum over operand slots, including the
context, is bounded below by the old floor even with repeated indices.
Source: `04-calculus.tex:223–241,245–313,407–432`. -/
theorem polynomial (law : MeasuredSweptList V near order Y) (X : PacketTuple C s)
    (p : PacketPolynomial s) (c : Fin v) (context : (Y c).core = C)
    (input : Fin s → Fin v) (selected : ∀ i, (Y (input i)).core = X.core i) :
    MeasuredSweptList V near order (Fin.snoc Y (framePolyAtom X p)) := by
  refine law.appendRule (law.finite.polynomial X p c context input selected) fun G shape => ⟨_,
    fun _ _ agrees => framePolyGrowthBound_sameShape X p _ (fun i => shape (input i)) _ (shape c) agrees,
    polynomialRule X p c context input selected G, ?_⟩
  intro floor positive
  refine ⟨floor / 2, half_pos positive, ?_⟩
  intro answers a old
  let rule := polynomialRule (V := V) X p c context input selected G
  let rates : rule.ReplyPrecision := fun _ _ src jn => (polynomialOperandRate src / 2, jn none)
  have reply : rule.ReplyWithPrecision rates := polynomialRule_replyWithPrecision X p c context input selected
  apply rule.shortSourceFloor_extend answers finSuccEquivLast finSuccEquivLast.injective
    (precision := rates) (@reply) a old
  intro e
  cases h : finSuccEquivLast e with
  | none =>
    simp only [ListRule.occurrencePrecision, rates]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.le_inf' _ _ (fun _ _ => le_rfl)
  | some i => exact (half_lt_self positive).le

#print axioms coordinate
#print axioms ordinaryAnalytic
#print axioms monomial
#print axioms polynomial

end MeasuredSweptList
end Hilbert16.CleanRoom.JointGrowth
