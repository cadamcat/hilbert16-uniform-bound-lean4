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
/-!
# The frame product rule at its canonical source request

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Retain the final product-rule clause of framePolyNumericalJoint_exists
at its explicit witnesses. Obtain the polynomial and background refinements
and both side inequalities from frameJointRequest. Apply
frameNumericalJointPreparation_exists and then
frameJointNumericalSelectedEstimates_exists on those same objects.
The clause does not use shape invariance of the input growth functions. -/
/-- The canonical source request and growth function satisfy the frame
product rule, before either witness is hidden in an existence statement.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyCanonicalProductRule {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ)
    (G₀ : PacketRequest m n k b → ℝ) :
    FrameProductRule A p G G₀ (frameJointRequest A p G G₀)
      (framePolyGrowthBound A p G G₀) := by
  intro R O hX hR κ T₀ u Z seed B c₀ hc₀ inp hinp hseed hinputGrowth hcontextGrowth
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
