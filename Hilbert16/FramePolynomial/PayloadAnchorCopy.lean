import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
/-! # Anchor tests retaining the same polynomial evaluations

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,245–313,704–794.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

def framePolyPayloadSourceTargets {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (T : PacketTargets (framePolyPayloadCore A p Z) R) :
    PacketTargets (framePolyCore A p) R :=
  ItemGuard.sourceTargets (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.sourceTargets (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) T)

/-- The target points are literally those of the payload targets. -/
theorem framePolyPayloadSourceTargets_point {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (T : PacketTargets (framePolyPayloadCore A p Z) R) :
    (framePolyPayloadSourceTargets A p Z T).point = T.point :=
  (ItemGuard.sourceTargets_point (framePolyCore A p) (framePolyInitialSourceDomains A p) _).trans
    (ItemGuard.sourceTargets_point (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) T)

def framePolyPayloadAnchorCopy {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions) :
    IndependentAnchorTests T expressions :=
  ItemGuard.anchorCopy (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.anchorCopy (framePolyCore A p) (framePolyInitialSourceDomains A p) I)

theorem framePolyPayloadAnchorCopy_subsequence {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions) :
    (framePolyPayloadAnchorCopy A p Z I).subsequence = I.subsequence :=
  (ItemGuard.anchorCopy_subsequence (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _).trans
    (ItemGuard.anchorCopy_subsequence (framePolyCore A p) (framePolyInitialSourceDomains A p) I)

/-- The copied tests are literally the original family. -/
theorem framePolyPayloadAnchorCopy_family {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions) :
    (framePolyPayloadAnchorCopy A p Z I).family = I.family :=
  (ItemGuard.anchorCopy_family (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _).trans
    (ItemGuard.anchorCopy_family (framePolyCore A p) (framePolyInitialSourceDomains A p) I)

theorem framePolyPayloadAnchorCopy_lift {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions)
    (q : ℕ) : ((framePolyPayloadAnchorCopy A p Z I).evaluation q).lift = (I.evaluation q).lift :=
  (ItemGuard.anchorCopy_lift (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ q).trans
    (ItemGuard.anchorCopy_lift (framePolyCore A p) (framePolyInitialSourceDomains A p) I q)

/-- The copied evaluations have the lifts of the evaluations they copy. -/
theorem framePolyPayloadEvaluation_lift {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation (framePolyCore A p) T) :
    (framePolyPayloadEvaluation A p Z (framePolyGuardedEvaluation A p E)).lift = E.lift :=
  (funext fun sign => funext fun j =>
    itemGuardEvaluation_lift (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ sign j).trans
    (funext fun sign => funext fun j =>
      itemGuardEvaluation_lift (framePolyCore A p) (framePolyInitialSourceDomains A p) E sign j)

/-- The evaluations are the copied evaluations of the original tests. -/
theorem framePolyPayloadAnchorCopy_evaluation {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions) :
    HEq (framePolyPayloadAnchorCopy A p Z I).evaluation (fun q => framePolyPayloadEvaluation A p Z
      (framePolyGuardedEvaluation A p (I.evaluation q))) :=
  ItemGuard.anchorCopyTwice_evaluation (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z) I

def framePolyPayloadAnchorCopy_geometry {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions)
    (G : UniformAnchorGeometry I) : UniformAnchorGeometry (framePolyPayloadAnchorCopy A p Z I) :=
  ItemGuard.anchorCopy_geometry (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ (ItemGuard.anchorCopy_geometry (framePolyCore A p) (framePolyInitialSourceDomains A p) I G)

theorem framePolyPayloadAnchorCopy_profile {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions)
    (profile : OrdinaryAnchorProfileData I) :
    Nonempty (OrdinaryAnchorProfileData (framePolyPayloadAnchorCopy A p Z I)) :=
  (ItemGuard.anchorCopy_profile (framePolyCore A p) (framePolyInitialSourceDomains A p) I profile).elim
    (ItemGuard.anchorCopy_profile (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _)

/-- The common differentiated bound of the original tests, copied to the payload core. -/
def framePolyPayloadAnchorCopy_bounds {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions)
    (B : DifferentiatedPacketBounds I.family I.evaluation) :
    DifferentiatedPacketBounds (framePolyPayloadAnchorCopy A p Z I).family
      (framePolyPayloadAnchorCopy A p Z I).evaluation :=
  ItemGuard.anchorCopy_bounds (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _
    (ItemGuard.anchorCopy_bounds (framePolyCore A p) (framePolyInitialSourceDomains A p) I B)

theorem framePolyPayloadAnchorCopy_growth {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTargets (framePolyPayloadCore A p Z) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (framePolyPayloadSourceTargets A p Z T) expressions)
    (J : PacketRequest m n k b) (g : ℝ)
    (growth : PacketLabelGrowth I.family I.evaluation J g) :
    PacketLabelGrowth (framePolyPayloadAnchorCopy A p Z I).family
      (framePolyPayloadAnchorCopy A p Z I).evaluation J g :=
  ItemGuard.anchorCopy_growth (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _
    (ItemGuard.anchorCopy_growth (framePolyCore A p) (framePolyInitialSourceDomains A p) I growth)

end Hilbert16.FramePolynomial
