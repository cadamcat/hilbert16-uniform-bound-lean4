import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolynomialTransitionOrigins
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# A common source request for the polynomial frame product rule

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The side weight needed by the canonical polynomial source remainders. -/
def frameJointRawSideNeed (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) : ℝ :=
  4 * (frameSourceChildGrowth A p R
    (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R

/-- The side weight needed by the canonical context background remainders. -/
def frameJointBackgroundSideNeed (A : PacketTuple C s) (p : PacketPolynomial s)
    (G₀ : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b) : ℝ :=
  4 * (|G₀ (frameBackgroundSourceRequest C
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)))| + 1) /
      frameBackgroundMargin C (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))

/-- Prepare all polynomial and background sources, with a side weight covering both remainders. -/
def frameJointRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (frameBackgroundSourceRequest C
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).raiseSideWeight
      (max (frameJointRawSideNeed A p G R) (frameJointBackgroundSideNeed A p G₀ R))

/-- The extra ordinary requirements and side loss leave the
polynomial transition expansion unchanged.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/
theorem frameJointRequest_transitions (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (L R : PacketRequest m n k b) :
    TransitionOrigins L.transitions R.transitions (frameJointRequest A p G G₀ L).transitions
      (frameJointRequest A p G G₀ R).transitions :=
  polySourceRequest_transitions A p L R

/-- The complete background source request refines the joint request. -/
theorem frameJointRequest_refines_background (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) :
    (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).Refines
        (frameJointRequest A p G G₀ R) :=
  (PacketRequest.growthExtension_raiseSideWeight _ _).refines

/-- Every polynomial source demand is included in the joint request. -/
theorem frameJointRequest_refines_source (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) :
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines
      (frameJointRequest A p G G₀ R) :=
  (frameBackgroundSourceRequest_refines C _).trans
    (frameJointRequest_refines_background A p G G₀ R)

/-- Source preparation keeps all retained join controls verbatim. -/
theorem frameJointRequest_controls (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) :
    (frameJointRequest A p G G₀ R).retainedJoins = R.retainedJoins ∧
    (frameJointRequest A p G G₀ R).maximumJoinEpsilon = R.maximumJoinEpsilon ∧
    (frameJointRequest A p G G₀ R).normalizations = R.normalizations :=
  ⟨rfl, rfl, rfl⟩

/-- Any overlaid family covering the joint request has enough side weight for both remainders. -/
theorem frameJointRequest_side (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (R O : PacketRequest m n k b) (hX : (frameJointRequest A p G G₀ R).Refines O) :
    frameJointRawSideNeed A p G R ≤ ((frameJointRequest A p G G₀ R).frameOverlay O).minimumSideWeight ∧
    frameJointBackgroundSideNeed A p G₀ R ≤
      ((frameJointRequest A p G G₀ R).frameOverlay O).minimumSideWeight := by
  have hweight : (frameJointRequest A p G G₀ R).minimumSideWeight ≤ O.minimumSideWeight :=
    hX.2.2.2.2.1
  have hmax : max (frameJointRawSideNeed A p G R) (frameJointBackgroundSideNeed A p G₀ R) ≤
      (frameJointRequest A p G G₀ R).minimumSideWeight := le_max_right _ _
  exact ⟨((le_max_left _ _).trans hmax).trans hweight,
    ((le_max_right _ _).trans hmax).trans hweight⟩

end Hilbert16.FramePolynomial
