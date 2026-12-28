import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSelectedMembers
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The numerical product rule for joint frame estimates

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- **The product rule for joint frame estimates.** For a polynomial in finitely many frame packets with given growth
constants, there are a request `Q R` refining the polynomial's source request and a growth constant `g` such that joint
frame estimates of a tuple containing the context and the inputs, on a family weakened to `(Q R).frameOverlay O`, give joint
frame estimates on the family weakened to `R.frameOverlay O` of every tuple whose members are members of that tuple or the
polynomial, from seeds with the context's lifts, with the same growth constants and `g` for the polynomial (from the
inputs' constants `G` and the context's `G₀`), the polynomial's transitions and background transitions at the source
truncations, and `Q R` keeping the retained joins, join epsilons and normalizations of `R`.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyNumericalJoint_exists {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ)
    (hG : ∀ e (R R' : PacketRequest m n k b), R.SameGrowthShape R' → G e R = G e R')
    (G₀ : PacketRequest m n k b → ℝ)
    (hG₀ : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → G₀ R = G₀ R') :
    ∃ (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ),
      (∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' → g R = g R') ∧
      (∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R)) ∧
      (∀ R, (Q R).SameJoinControls R) ∧
      FrameProductRule A p G G₀ Q g := by
  refine ⟨frameJointRequest A p G G₀, framePolyGrowthBound A p G G₀, ?_, ?_, ?_, ?_⟩
  · intro R R' h
    exact framePolyGrowthBound_sameShape A p G hG G₀ hG₀ h
  · exact frameJointRequest_refines_source A p G G₀
  · exact frameJointRequest_controls A p G G₀
  · intro R O hX hR κ T₀ u Z seed B c₀ hc₀ inp hinp hseed hinputGrowth hcontextGrowth
      t Y pick seed' hpick hnone hs
    have hsrc := frameJointRequest_refines_source A p G G₀ R
    have hbg := frameJointRequest_refines_background A p G G₀ R
    obtain ⟨hside, hbgside⟩ := frameJointRequest_side A p G G₀ R O hX
    obtain ⟨P⟩ := frameNumericalJointPreparation_exists A p R (frameJointRequest A p G G₀ R) O
      hsrc hX hR T₀ Z seed B c₀ hc₀ inp hinp hseed hbg G hinputGrowth G₀ hcontextGrowth
      hside hbgside
    exact frameJointNumericalSelectedEstimates_exists A p R (frameJointRequest A p G G₀ R) O
      hsrc hX hR T₀ Z seed B c₀ hc₀ inp hinp hseed P G G₀ hinputGrowth hcontextGrowth
      Y pick hpick hnone seed' hs


end Hilbert16.FramePolynomial
