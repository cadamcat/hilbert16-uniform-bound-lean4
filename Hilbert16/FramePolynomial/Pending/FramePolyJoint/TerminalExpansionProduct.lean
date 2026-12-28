import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OmittedPairs
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.WeightedSourceExpansionProduct
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Full finite terminal product jets on the actual input family

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- The actual terminal factor expansions multiply to the full finite
source-pair jet sum before any retained/omitted filtering.
Source: 04-calculus.tex:46–49,280–309. -/
theorem frameSourceTerminalProduct_expansions
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (u : RawProductIndex (polyRawFamily A f)
      (polyRawFamily A g) t.sign t.band.castSucc α)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).domain) :
    ((wordSplits word).map fun uv =>
      polySourceTerminalExpansionJet A (context i) t.sign t.band hlast
        f u.val.1
        (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
        uv.1 z *
      polySourceTerminalExpansionJet A (context i) t.sign t.band hlast
        g u.val.2
        (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
        uv.2 z).sum =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z := by
  exact finiteWeightedSourceExpansion_product (context i) t.sign t.band _ _
    (fun a v => complexIndependentJet v
      (fun y => (polyTerminalCoefficient A f t.sign
        (castLeaf (PacketLabel.child t.band u.val.1 a.val) hlast)).value (ordinaryProjection y))
      ((T.test i).input z))
    (fun c w => complexIndependentJet w
      (fun y => (polyTerminalCoefficient A g t.sign
        (castLeaf (PacketLabel.child t.band u.val.2 c.val) hlast)).value (ordinaryProjection y))
      ((T.test i).input z))
    word z ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl hz)

end Hilbert16.FramePolynomial
