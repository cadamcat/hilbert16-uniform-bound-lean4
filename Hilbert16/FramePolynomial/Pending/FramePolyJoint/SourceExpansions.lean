import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Finite source expansions on the actual input family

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

/-- The nonterminal finite expansion keeps each child's actual evaluation and source budget. -/
def frameSourceNonterminalExpansionJet (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
      t.sign t.band α M).terms.attach,
    ((wordSplits word).map fun uv =>
      transitionWeightJet (context i) t.sign t.band a.val uv.1 z *
        (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
          t ht hj q α M hq a.val a.property).jet uv.2 z).sum

/-- A nonterminal parent jet is its canonical source remainder plus its finite expansion. -/
theorem frameSourceNonterminalParent_split (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band q α
      (frameSourceParentPrefixes A p R X hsrc t ht q α M hq)).jet word z =
      frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i
        t ht hj q α M hq word z +
      frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i
        t ht hj q α M hq word z := by
  have h : frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i
      t ht hj q α M hq word z =
      (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band q α
        (frameSourceParentPrefixes A p R X hsrc t ht q α M hq)).jet word z -
      frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i
        t ht hj q α M hq word z := rfl
  rw [h, sub_add_cancel]

/-- A terminal parent jet splits using the ordinary coefficient expansion on the same lift. -/
theorem frameSourceTerminalParent_split (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band q α
      (frameSourceParentPrefixes A p R X hsrc t ht q α M hq)).jet word z =
      frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i
        t ht hlast q α M hq word z +
      polySourceTerminalExpansionJet A (context i) t.sign t.band hlast q α M word z := by
  unfold frameSourceTerminalRemainderJet frameSubTerminalRemainderJet
    polySourceTerminalExpansionJet
  rw [← Finset.sum_attach
    (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms
    (fun a => ((wordSplits word).map fun uv =>
      transitionWeightJet (context i) t.sign t.band a uv.1 z *
        complexIndependentJet uv.2
          (fun y => (polyTerminalCoefficient A q t.sign
            (castLeaf (PacketLabel.child t.band α a) hlast)).value
            (ordinaryProjection y)) ((T.test i).input z)).sum)]
  exact (sub_add_cancel _ _).symm

end Hilbert16.FramePolynomial
