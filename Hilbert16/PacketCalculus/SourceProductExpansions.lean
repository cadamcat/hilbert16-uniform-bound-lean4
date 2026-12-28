import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Finite expansions at the original recursive product sources -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The exact deeper budget paid by the opposite factor's support lower bound.
Source: 04-calculus.tex:280–304. -/
def sourceFactorBudget (tree : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (M : ℝ) : ℝ :=
  max 0 M - min 0 (childLowerBound tree sign j α) + 1

/-- The actual nonterminal finite expansion on the original preparation.
Source: 04-calculus.tex:291–309. -/
def polySourceNonterminalExpansionJet (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band α M).terms.attach,
    ((wordSplits word).map fun uv =>
      transitionWeightJet E t.sign t.band a.val uv.1 z *
        (polySourceChildEvaluation A p hsrc E t ht hj q α M hq a.val a.property).jet
          uv.2 z).sum

/-- The actual finite terminal expansion in ordinary coefficient jets.
Source: 04-calculus.tex:46–49,291–309. -/
def polySourceTerminalExpansionJet (A : PacketTuple C s)
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (hlast : j.val + 1 = m)
    (q : PacketPolynomial s) (α : Space j.val) (M : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree sign j α M).terms.attach,
    ((wordSplits word).map fun uv =>
      transitionWeightJet E sign j a.val uv.1 z *
        complexIndependentJet uv.2
          (fun y => (polyTerminalCoefficient A q sign
            (castLeaf (PacketLabel.child j α a.val) hlast)).value (ordinaryProjection y))
          (T.input z)).sum

/-- A pair of actual nonterminal coefficient jets, at both literal deeper
source budgets, with their combined weight and every derivative allocation.
Source: 04-calculus.tex:280–309. -/
def polySourceNonterminalProductPairJet (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
      (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
    (a : (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree t.sign t.band
      u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
        t.sign t.band u.val.2 M)).terms)
    (c : (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree t.sign t.band
      u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
        t.sign t.band u.val.1 M)).terms)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  polySourceWeightedPairJet E t.sign t.band (a.val + c.val)
    (fun v => (polySourceChildEvaluation A p hsrc E t ht hj f u.val.1
      (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
      (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u).1 a.val a.property).jet v z)
    (fun w => (polySourceChildEvaluation A p hsrc E t ht hj g u.val.2
      (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
      (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u).2 c.val c.property).jet w z)
    word z

/-- A pair of original terminal coefficient jets at a reachable parent fiber.
Source: 04-calculus.tex:46–49,280–309. -/
def polySourceTerminalProductPairJet (A : PacketTuple C s)
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (hlast : j.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space j.val)
    (u : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α)
    (a c : ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  polySourceWeightedPairJet E sign j (a + c)
    (fun v => complexIndependentJet v
      (fun y => (polyTerminalCoefficient A f sign
        (castLeaf (PacketLabel.child j u.val.1 a) hlast)).value (ordinaryProjection y))
      (T.input z))
    (fun w => complexIndependentJet w
      (fun y => (polyTerminalCoefficient A g sign
        (castLeaf (PacketLabel.child j u.val.2 c) hlast)).value (ordinaryProjection y))
      (T.input z)) word z

end Hilbert16.PacketCalculus.SourceAlgebra
