import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
/-! # The common later request before the numerical angles

Use the caller's box if it covers the newly active items. Otherwise
take a fitting box determined by the ordinary demand of the operand.
The working side, orders and backstep are computed at the same finite
demands. Only the contour angles vary within this class.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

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

end Hilbert16.CleanRoom.JointGrowth.ListRule
