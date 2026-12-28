import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.CanonicalProductRule
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Joint frame estimates with the canonical request retained

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Keep the actual polynomial and background source preparation visible
in the joint rule. Its room is the canonical source room; raising the side
weight makes no further room cut. The growth invariant and retained-join
controls are those of the same explicit witnesses.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyCanonicalJoint {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ)
    (hG : ∀ e (R R' : PacketRequest m n k b), R.SameGrowthShape R' → G e R = G e R')
    (G₀ : PacketRequest m n k b → ℝ)
    (hG₀ : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → G₀ R = G₀ R') :
    (∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
      framePolyGrowthBound A p G G₀ R = framePolyGrowthBound A p G G₀ R') ∧
    (∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines
      (frameJointRequest A p G G₀ R)) ∧
    (∀ R, (frameJointRequest A p G G₀ R).SameJoinControls R) ∧
    FrameProductRule A p G G₀ (frameJointRequest A p G G₀)
      (framePolyGrowthBound A p G G₀) := by
  refine ⟨?_, frameJointRequest_refines_source A p G G₀,
    frameJointRequest_controls A p G G₀, framePolyCanonicalProductRule A p G G₀⟩
  intro R R' h
  exact framePolyGrowthBound_sameShape A p G hG G₀ hG₀ h

end Hilbert16.FramePolynomial
