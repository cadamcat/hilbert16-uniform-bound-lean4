import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansions
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Actual source child pairs omitted by a product truncation

Source: 04-calculus.tex:46–49,280–309; 03-separation.tex:142–155.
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

/-- A combined-weight pair of actual nonterminal child jets at the literal factor budgets. -/
def frameSourceNonterminalProductPairJet (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (u : RawProductIndex (polyRawFamily A f)
      (polyRawFamily A g) t.sign t.band.castSucc α)
    (a : (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band
      u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
        t.sign t.band u.val.2 M)).terms)
    (c : (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band
      u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
        t.sign t.band u.val.1 M)).terms)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  polySourceWeightedPairJet (context i) t.sign t.band (a.val + c.val)
    (fun v => (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f u.val.1
      (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
      (polySourceProductFactors_mem A t.sign t.band p f g
        t.prefixValues α t.budget M hmul u).1 a.val a.property).jet v z)
    (fun w => (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g u.val.2
      (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
      (polySourceProductFactors_mem A t.sign t.band p f g
        t.prefixValues α t.budget M hmul u).2 c.val c.property).jet w z)
    word z

/-- The omitted sum keeps every factor pair whose combined exponent is absent from the output truncation. -/
def frameSourceNonterminalOmittedPairJet (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (∑ u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α,
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
          then 0 else frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M hmul u a c word z)

/-- The omitted sum keeps every factor pair whose combined exponent is absent from the output truncation. -/
def frameSourceTerminalOmittedPairJet (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (∑ u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α,
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
          then 0 else polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z)



end Hilbert16.FramePolynomial
