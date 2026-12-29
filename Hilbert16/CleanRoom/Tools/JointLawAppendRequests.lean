import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
/-! # Request alignment for appending a frame member -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {W W' : PacketRequest m n k b} {ι : Type}

private theorem background_cast_trans {a c d : ℕ} (H : ControlledBackground a)
    (h : a = c) (h' : c = d) : (H.cast h).cast h' = H.cast (h.trans h') := by
  subst c
  subst d
  rfl

theorem family_weaken_trans {S : PacketRequest m n k b}
    (A : ControlledPacketTests F b W' ι) (h : S.Refines W) (h' : W.Refines W')
    (order : S.taylorOrder = W.taylorOrder) (order' : W.taylorOrder = W'.taylorOrder) :
    (A.weaken h' order').weaken h order = A.weaken (h.trans h') (order.trans order') := by
  dsimp only [ControlledPacketTests.weaken]
  simp only [background_cast_trans, PacketTest.weaken_trans]

end Hilbert16.CleanRoom.JointGrowth
