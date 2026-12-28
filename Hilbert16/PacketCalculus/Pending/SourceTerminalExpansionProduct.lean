import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.WeightedSourceExpansionProduct
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Full finite terminal factor expansion jets -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–49,280–309.
Apply finiteWeightedSourceExpansion_product to the two literal deeper
terminal child sets and their ORIGINAL ordinary coefficient jets. Unfold
polySourceTerminalExpansionJet and polySourceTerminalProductPairJet. The
coefficient derivatives are arbitrary values in that algebraic identity;
no additional analyticity, representative or coefficient domain is assumed.
-/
/-- The actual terminal factor expansions multiply to the full finite
source-pair jet sum before any retained/omitted filtering.
Source: 04-calculus.tex:46–49,280–309. -/
theorem polySourceTerminalProduct_expansions
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
      (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((A_base.test i).geometry.room t.sign t.band).domain) :
    ((wordSplits word).map fun uv =>
      polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast
        f u.val.1
        (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
        uv.1 z *
      polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast
        g u.val.2
        (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
        uv.2 z).sum =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z := by
  exact finiteWeightedSourceExpansion_product (E_base i) t.sign t.band _ _
    (fun a v => complexIndependentJet v
      (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
        (castLeaf (PacketLabel.child t.band u.val.1 a.val) hlast)).value (ordinaryProjection y))
      ((A_base.test i).input z))
    (fun c w => complexIndependentJet w
      (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
        (castLeaf (PacketLabel.child t.band u.val.2 c.val) hlast)).value (ordinaryProjection y))
      ((A_base.test i).input z))
    word z hz

end Hilbert16.PacketCalculus.SourceAlgebra
