import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularPolynomialFormationPrecision
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReceipt
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredReply
import Hilbert16.CleanRoom.Calculus.ScheduledOperandControls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialMember
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The finite controls of coordinates, monomials and polynomials

Growth prices are fixed on requests with the same labels, uses,
transitions and derivative words. The child sums and the positive
gap margins use these same data before selecting a contour.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,223–241,245–354,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.OwningSymbols ReserveDraft
open private polynomialOperandRate from Hilbert16.CleanRoom.Calculus.AngularPolynomialFormationPrecision

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {x : Fin v}

theorem coordinateSideBefore (P : RealPacketField Tag F n b) (j : Fin n) :
    NeedBeforeCeiling (coordinateOperandMap P j).map.sideNeed := fun _ _ _ _ => rfl

theorem monomialSideBefore (P : FrameAtom C) (γ : Space m) :
    NeedBeforeCeiling (monomialOperandMap P γ).map.sideNeed := by
  intro R Q same K
  cases R
  cases Q
  cases same
  dsimp only at *
  subst_vars
  rfl

theorem monomialRule_numerical (shape : ∀ R Q, R.SameGrowthShape Q → G x R = G x Q) (γ : Space m) :
    ((monomialOperandMap (Y x) γ).rule (V := V) G shape).Numerical :=
  OperandMap.numerical shape _ (monomialSideBefore (Y x) γ) (fun _ => ⟨rfl, rfl⟩)

variable (X : PacketTuple C s) (p : PacketPolynomial s) (c : Fin v) (context : (Y c).core = C)
  (pick : Fin s → Fin v) (selected : ∀ i, (Y (pick i)).core = X.core i)

set_option maxHeartbeats 3200000 in
theorem frameJointWeight_same (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    {R Q : PacketRequest m n k b} (same : R.SameExceptAngles Q) :
    (frameJointRequest X p (G ∘ pick) (G c) Q).minimumSideWeight =
      (frameJointRequest X p (G ∘ pick) (G c) R).minimumSideWeight := by
  have source : (polyOrdinarySourceRequest X p (polyTransitionClosure X p Q)).SameGrowthShape
      (polyOrdinarySourceRequest X p (polyTransitionClosure X p R)) := by
    cases R
    cases Q
    obtain ⟨pre, back, side⟩ := same
    cases pre
    dsimp only at *
    subst_vars
    exact ⟨rfl, rfl, rfl, rfl⟩
  have background := frameBackgroundSourceRequest_sameShape C _ source
  have weight := shape c _ _ background
  have sum : (∑ e : Fin s, |(G ∘ pick) e (polyOrdinarySourceRequest X p (polyTransitionClosure X p Q))|) =
      ∑ e : Fin s, |(G ∘ pick) e (polyOrdinarySourceRequest X p (polyTransitionClosure X p R))| :=
    Finset.sum_congr rfl fun e _ => congrArg abs (shape (pick e) _ _ source)
  simp only [frameJointRequest, PacketRequest.raiseSideWeight, frameJointRawSideNeed,
    frameJointBackgroundSideNeed, weight, sum]
  cases R
  cases Q
  obtain ⟨pre, back, side⟩ := same
  cases pre
  dsimp only at *
  subst_vars
  rfl

theorem polynomialRule_numerical (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) :
    (polynomialRule (V := V) X p c context pick selected G).Numerical := by
  let rule := polynomialRule (V := V) X p c context pick selected G
  constructor
  · intro R Q same
    exact ⟨rule.next_before same.toSameBeforeCeiling, same.backstep, same.minimumSideWeight⟩
  · intro i R Q same
    refine ⟨rule.need_before i same.toSameBeforeCeiling, ?_, ?_⟩
    · change (polynomialNeed X p G c pick i Q).backstep = (polynomialNeed X p G c pick i R).backstep
      unfold polynomialNeed
      split <;> exact same.backstep
    · change (polynomialNeed X p G c pick i Q).minimumSideWeight = (polynomialNeed X p G c pick i R).minimumSideWeight
      unfold polynomialNeed
      split
      · exact frameJointWeight_same X p c pick shape same
      · exact same.minimumSideWeight

theorem polynomialRule_transfersControls (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v)) :
    (polynomialRule X p c context pick selected G).TransfersControls S place := by
  let rule := polynomialRule (V := V) X p c context pick selected G
  let rates : rule.ReplyPrecision := fun _ _ src jn => (polynomialOperandRate src / 2, jn none)
  have reply : rule.ReplyWithPrecision rates := polynomialRule_replyWithPrecision X p c context pick selected
  intro family controls
  have positive := controls.sourcePrecision_positive
  refine ⟨{ controls with sourcePrecision := controls.sourcePrecision / 2, sourcePrecision_positive := half_pos positive }, ?_⟩
  intro a part paid
  apply rule.scheduledRepliesAtControls S place (precision := rates) (@reply) a part paid _ (half_pos positive)
  intro e _
  cases place e with
  | none =>
    simp only [ListRule.scheduledPrecision, rates]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.le_inf' _ _ (fun _ _ => le_rfl)
  | some i => exact (half_lt_self positive).le

#print axioms coordinateSideBefore
#print axioms monomialRule_numerical
#print axioms polynomialRule_numerical
#print axioms polynomialRule_transfersControls

end Hilbert16.CleanRoom.JointGrowth
