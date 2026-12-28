import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularPolynomialFormationPrecision
import Hilbert16.CleanRoom.Calculus.AngularRetainedListReserve
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraNumerical
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledUniformExtension
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
/-! # Precision of the algebra rules on every admitted trial family

The chosen fraction of input precision is independent of the family
and of the angles. It is measured on the same estimates as the cuts
and short windows.
Source: `03-separation.tex:91–112,142–172,191–205`,
`04-calculus.tex:34–77,223–241,245–354,407–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.OwningSymbols ReserveDraft Hilbert16.RetestCompatibility.DerivativePassive
open private polynomialOperandRate from Hilbert16.CleanRoom.Calculus.AngularPolynomialFormationPrecision

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {x : Fin v} {Z : FrameAtom C}

theorem OperandMap.transfersFloors (f : OperandMap (Y x) Z) (S : PreparedListAnswerData V Y G)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (factor : ℝ) (positive : 0 < factor)
    (estimates : f.EstimatesWithPrecision (fun _ _ source join source' join' =>
      factor * source ≤ source' ∧ join' = join))
    (place : Fin w → Option (Fin v)) :
    (f.rule (V := V) G shape).TransfersFloors S place := by
  let rule := f.rule (V := V) G shape
  let precision : rule.ReplyPrecision := fun _ _ source join => (factor * source (), join ())
  have reply : rule.ReplyWithPrecision precision :=
    f.rule_replyWithPrecision G shape (fun _ _ => factor) (fun _ _ => positive.le) (@estimates)
  intro r pos
  let next := min r (factor * r)
  have lower : 0 < next := lt_min pos (mul_pos positive pos)
  refine ⟨next, lower, fun a part paid family => ?_⟩
  apply rule.scheduledRepliesAtControls S place (precision := precision) (@reply) a part (paid family) next lower
  intro e _
  cases place e with
  | none => exact min_le_right _ _
  | some i => exact min_le_left _ _

theorem DerivativeRule.scheduledOperand_transfersFloors
    {D : PacketData (Y x).core} {slot : ComplexDerivativeSlot (n + k)}
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (dependent : DependentListItemsRead (Y x).core D)
    (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v)) :
    ((scheduledOperand (slot := slot) dependent).rule (V := V) G shape).TransfersFloors S place :=
  (scheduledOperand (slot := slot) dependent).transfersFloors S shape (1 / 2) (by norm_num)
    (retainedOperandMap_with_reserve (slot := slot) dependent (by norm_num) (by norm_num)) place

theorem polynomialRule_transfersFloors
    (X : PacketTuple C s) (p : PacketPolynomial s) (c : Fin v) (context : (Y c).core = C)
    (pick : Fin s → Fin v) (selected : ∀ i, (Y (pick i)).core = X.core i)
    (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v)) :
    (polynomialRule X p c context pick selected G).TransfersFloors S place := by
  let rule := polynomialRule (V := V) X p c context pick selected G
  let rates : rule.ReplyPrecision := fun _ _ src jn => (polynomialOperandRate src / 2, jn none)
  have reply : rule.ReplyWithPrecision rates := polynomialRule_replyWithPrecision X p c context pick selected
  intro r pos
  refine ⟨r / 2, half_pos pos, fun a part paid family => ?_⟩
  apply rule.scheduledRepliesAtControls S place (precision := rates) (@reply) a part (paid family) _ (half_pos pos)
  intro e _
  cases place e with
  | none =>
    simp only [ListRule.scheduledPrecision, rates]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.le_inf' _ _ (fun _ _ => le_rfl)
  | some i => exact (half_lt_self pos).le

#print axioms OperandMap.transfersFloors
#print axioms DerivativeRule.scheduledOperand_transfersFloors
#print axioms polynomialRule_transfersFloors

end Hilbert16.CleanRoom.JointGrowth
