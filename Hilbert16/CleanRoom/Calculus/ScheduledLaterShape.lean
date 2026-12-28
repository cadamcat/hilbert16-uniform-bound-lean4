import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OwningSymbols.NeedCeiling
/-! # The common later request before the numerical angles

Use the caller's box if it covers the newly active items. Otherwise
take a fitting box determined by the ordinary demand of the operand.
The working side, orders and backstep are computed at the same finite
demands. Only the contour angles vary within this class.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (place : Fin w → Option (Fin v))
  (O : PacketRequest m n k b) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w))
  (R : ListRequest m n k w b)

def FitsLater (Y : Fin v → FrameAtom C) (Z : FrameAtom C) (place : Fin w → Option (Fin v))
    (O : PacketRequest m n k b) (I : Fin w → PacketRequest m n k b) (P : Set (Fin w))
    (R : ListRequest m n k w b) : Prop :=
  ∀ e ∈ P, OrdinaryRoomFits (extendedList Y Z (place e)).core
    ((O.withItems (I e)).withRoom R.controls.ordinary) (R.member e)

open Classical in
def laterBox : OrdinaryRoom n b :=
  if FitsLater Y Z place O I P R then R.controls.ordinary
  else if h : ∃ e, place e = none then
    let J := rule.next (R.member h.choose)
    (exists_fittingRoom Z.core J.unitAngles (rule.need (rule.operand rule.top) J).ordinary).choose
  else R.controls.ordinary

def laterOrders : PacketRequest m n k b :=
  let D e := rule.need (rule.operand rule.top) (rule.next (R.member e))
  let side := (∑ e, |(D e).minimumSideWeight|) + ∑ e, |rule.side (rule.next (R.member e))|
  (raiseOrders R.controls side (∑ e, (D e).jetOrder) (∑ e, (D e).taylorOrder)
    (∑ e, |(D e).backstep|)).withRoom (rule.laterBox place O I P R)

variable {R} {Q : ListRequest m n k w b}

theorem memberExceptAngles (fixed : R.controls.SameExceptAngles Q.controls)
    (items : Q.items = R.items) (e : Fin w) : (R.member e).SameExceptAngles (Q.member e) := by
  unfold ListRequest.member
  rw [items]
  exact ⟨⟨rfl, fixed.retainedJoins, rfl, rfl, rfl, rfl, fixed.jetOrder, fixed.taylorOrder,
    fixed.angularBufferPowers, fixed.safeIntervalLength, fixed.collarWindowConstant, fixed.ordinary, rfl⟩,
    fixed.backstep, fixed.minimumSideWeight⟩

theorem laterBox_eq (numeric : rule.Numerical) (fixed : R.controls.SameExceptAngles Q.controls) (items : Q.items = R.items) :
    rule.laterBox place O I P Q = rule.laterBox place O I P R := by
  classical
  have iff : FitsLater Y Z place O I P Q ↔ FitsLater Y Z place O I P R := by
    unfold FitsLater ListRequest.member
    rw [items, fixed.ordinary]
    exact Iff.rfl
  simp only [laterBox, iff, fixed.ordinary]
  split
  · rfl
  split
  · rename_i h
    have same := rule.next_before (memberExceptAngles fixed items h.choose).toSameBeforeCeiling
    have room := rule.need_before (rule.operand rule.top) same
    have control : (rule.next (Q.member h.choose)).unitAngles = (rule.next (R.member h.choose)).unitAngles := by
      exact (numeric.closure (memberExceptAngles fixed items h.choose)).unitAngles_eq
    exact congrArg₂ (fun W O => (exists_fittingRoom Z.core W O).choose) control room.ordinary
  · rfl

theorem laterOrders_same (numeric : rule.Numerical) (fixed : R.controls.SameExceptAngles Q.controls)
    (items : Q.items = R.items) :
    (rule.laterOrders place O I P R).SameExceptAngles (rule.laterOrders place O I P Q) := by
  have closure (e) := numeric.closure (memberExceptAngles fixed items e)
  have old (e) := numeric.operand (rule.operand rule.top) (closure e)
  have wt (e) := rule.side_shape _ _ (closure e).toSameBeforeCeiling.sameGrowthShape
  refine ⟨⟨fixed.labels, fixed.retainedJoins, fixed.domainUses, fixed.derivatives, fixed.transitions,
    fixed.normalizations, ?_, ?_, fixed.angularBufferPowers, fixed.safeIntervalLength, fixed.collarWindowConstant,
    rule.laterBox_eq place O I P numeric fixed items, fixed.ordinaryDomainRequirements⟩, ?_, ?_⟩
  · exact congrArg₂ max fixed.jetOrder (Finset.sum_congr rfl fun e _ => (old e).jetOrder)
  · exact congrArg₂ max fixed.taylorOrder (Finset.sum_congr rfl fun e _ => (old e).taylorOrder)
  · exact congrArg₂ max fixed.backstep (Finset.sum_congr rfl fun e _ => congrArg abs (old e).backstep)
  · exact congrArg₂ max fixed.minimumSideWeight (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun e _ => congrArg abs (old e).minimumSideWeight)
      (Finset.sum_congr rfl fun e _ => congrArg abs (wt e).symm))

#print axioms laterBox_eq
#print axioms laterOrders_same

end Hilbert16.CleanRoom.JointGrowth.ListRule
