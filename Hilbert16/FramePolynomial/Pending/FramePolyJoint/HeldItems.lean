import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Held item coverage of the polynomial frame request

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The actual polynomial frame request preserves the items of the previous
source preparation. Its side-weight and derivative controls leave those
items fixed. -/
theorem frameJointRequest_heldItems (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (frameJointRequest A p G G₀ R) (frameJointRequest A p G G₀ Q) := by
  have paid := framePolynomialSource_heldItems C A p kept
  exact ⟨paid.labels, paid.uses, paid.normalizations, paid.transitions, paid.earlierTransitions⟩

#print axioms frameJointRequest_heldItems

end Hilbert16.FramePolynomial
