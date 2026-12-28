import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.WeightedSourceExpansionProduct
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Full finite nonterminal factor expansion jets -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
Unfold the two actual source expansions and the actual pair jet. Apply
finiteWeightedSourceExpansion_product to their literal deeper child sets and
original coefficient jets. Factor-source memberships are the two projections
of polySourceProductFactors_mem, so proof irrelevance aligns the prepared
child evaluations without a separate source preparation or caller premise.
-/
/-- The two actual nonterminal factor expansions multiply to the complete
finite source-pair jet sum at the exact deeper budgets.
Source: 04-calculus.tex:280–309. -/
theorem polySourceNonterminalProduct_expansions
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
      (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room t.sign t.band).domain) :
    ((wordSplits word).map fun uv =>
      polySourceNonterminalExpansionJet A p hsrc E t ht hj f u.val.1
        (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
        (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
          t.prefixValues α t.budget M hmul u).1 uv.1 z *
      polySourceNonterminalExpansionJet A p hsrc E t ht hj g u.val.2
        (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
        (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
          t.prefixValues α t.budget M hmul u).2 uv.2 z).sum =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          polySourceNonterminalProductPairJet A p hsrc E t ht hj f g α M hmul u a c word z := by
  exact finiteWeightedSourceExpansion_product E t.sign t.band _ _
    (fun a v => (polySourceChildEvaluation A p hsrc E t ht hj f u.val.1
      (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
      (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u).1 a.val a.property).jet v z)
    (fun c w => (polySourceChildEvaluation A p hsrc E t ht hj g u.val.2
      (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
      (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u).2 c.val c.property).jet w z)
    word z hz

end Hilbert16.PacketCalculus.SourceAlgebra
