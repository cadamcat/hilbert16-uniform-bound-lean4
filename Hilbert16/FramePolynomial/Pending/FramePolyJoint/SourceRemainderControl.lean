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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Remainder controls at the actual recursive source occurrences

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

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

/-- A nonterminal source remainder retains its own prefix and budget on the original inputs. -/
def frameSourceNonterminalRemainderJet (i : ι) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hj : t.band.val + 1 < m) (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  frameSubNonterminalRemainderJet A X O hXO T context source bands i
    ⟨t.sign, t.band, α, M⟩ hj q
    (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms
    (frameSourceParentPrefixes A p R X hsrc t ht q α M hq)
    (frameSourceChildFringePrefixes A p R X hsrc t ht hj q α M hq) word z

/-- A terminal source remainder uses the same original inputs and ordinary coefficient functions. -/
def frameSourceTerminalRemainderJet (i : ι) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hlast : t.band.val + 1 = m) (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  frameSubTerminalRemainderJet A X O hXO T context source bands i
    ⟨t.sign, t.band, α, M⟩ hlast q
    (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms
    (frameSourceParentPrefixes A p R X hsrc t ht q α M hq) word z

/-- Uniform remainder control for every occurrence of one subexpression in the original
recursive source list, with the original inputs fixed throughout the induction.
At each step the parent and any proper children use the actual joint
domains, inside the original window.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,245–313. -/
structure FrameSourceRemainderControl (Hbase : RateThreshold m) (q : PacketPolynomial s) where
  threshold : RateThreshold m
  constant : ℝ
  constant_nonnegative : 0 ≤ constant
  expressions : ∀ e ∈ threshold.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1
  nonterminal : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives → ∀ z : ℂ,
    z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
    z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band →
    z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
    (T.test i).InWindow Hbase z.re →
    threshold.Ready (T.test i).path z.re →
    ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i
      t ht hj q α M hq word z‖ ≤
      constant * Real.exp (-M * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)
  terminal : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives → ∀ z : ℂ,
    z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
    z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band →
    (T.test i).InWindow Hbase z.re →
    threshold.Ready (T.test i).path z.re →
    ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i
      t ht hlast q α M hq word z‖ ≤
      constant * Real.exp (-M * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- Constant subexpressions supply zero remainder control on every family. -/
theorem frameSourceRemainderControl_constant (Hbase : RateThreshold m) (c : ℂ) :
    ∃ W : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Hbase (.constant c),
      W.threshold.comparisons = [] := by
  refine ⟨{
    threshold := ⟨[]⟩
    constant := 0
    constant_nonnegative := le_rfl
    expressions := by intro e he; simp at he
    nonterminal := ?_
    terminal := ?_ }, rfl⟩
  · intro t ht hj α M hq i word hw z hz _parent _next hbase hr
    change ‖frameSubNonterminalRemainderJet A X O hXO T context source bands i
      ⟨t.sign, t.band, α, M⟩ hj (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band α M).terms
      (frameSourceParentPrefixes A p R X hsrc t ht (.constant c) α M hq)
      (frameSourceChildFringePrefixes A p R X hsrc t ht hj (.constant c) α M hq) word z‖ ≤ _
    rw [frameSubNonterminalRemainderJet_constant]
    simp
  · intro t ht hlast α M hq i word hw z hz _parent hbase hr
    change ‖frameSubTerminalRemainderJet A X O hXO T context source bands i
      ⟨t.sign, t.band, α, M⟩ hlast (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band α M).terms
      (frameSourceParentPrefixes A p R X hsrc t ht (.constant c) α M hq) word z‖ ≤ _
    rw [frameSubTerminalRemainderJet_constant]
    simp

end Hilbert16.FramePolynomial
