import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
/-! # Announcing the source precision of an unreserved list -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open LaterWordsDraft ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {near : Set (ComplexSpace n)} {order : ℕ}

/-- A one-operand operation keeps the smaller of the old precision
and the guaranteed share of that precision in the new output.
Source: `04-calculus.tex:223–241,249–285,315–354,407–432`. -/
theorem OperandMap.shortSourceFloor_extend {x : Fin v} (f : OperandMap (Y x) Z) (S : ListAnswers V Y G)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (factor : ℝ) (nonnegative : 0 ≤ factor)
    (estimates : f.EstimatesWithPrecision (fun _ _ source join source' join' =>
      factor * source ≤ source' ∧ join' = join))
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (a : LongAnswer S w) {floor : ℝ} (old : S.ShortSourceFloor a.inner floor) :
    ((f.rule (V := V) G shape).extend S place injective).ShortSourceFloor a (min floor (factor * floor)) := by
  let rule := f.rule (V := V) G shape
  let precision : rule.ReplyPrecision := fun _ _ source join => (factor * source (), join ())
  have reply : rule.ReplyWithPrecision precision :=
    f.rule_replyWithPrecision G shape (fun _ _ => factor) (fun _ _ => nonnegative) (@estimates)
  apply rule.shortSourceFloor_extend S place injective (precision := precision) (@reply) a old
  intro e
  cases h : place e with
  | none => exact min_le_right _ _
  | some i => exact min_le_left _ _

end Hilbert16.CleanRoom.JointGrowth
