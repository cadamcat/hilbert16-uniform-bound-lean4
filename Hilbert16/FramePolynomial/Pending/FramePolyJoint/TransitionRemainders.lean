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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluationJets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Transition remainders of subexpressions on one family

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- A nonterminal subexpression remainder with actual parent and child evaluations. -/
def frameSubNonterminalRemainderJet (i : ι) (t : TransitionRequest m)
    (h : t.band.val + 1 < m) (q : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
    (hchild : ∀ a ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues a),
      FrameFringeOperandRequested X t h β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band q
    t.prefixValues hparent).jet word z -
    ∑ a ∈ terms.attach,
      ((wordSplits word).map fun uv =>
        transitionWeightJet (context i) t.sign t.band a.1 uv.1 z *
          (frameSubFringeEvaluation A X O hXO T source context bands i t h q (Fin.snoc t.prefixValues a.1) (hchild a.1 a.2)).jet uv.2 z).sum

/-- A terminal remainder uses the actual ordinary coefficient functions of its children. -/
def frameSubTerminalRemainderJet (i : ι) (t : TransitionRequest m)
    (hlast : t.band.val + 1 = m) (q : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band q
    t.prefixValues hparent).jet word z -
    ∑ a ∈ terms,
      ((wordSplits word).map fun uv =>
        transitionWeightJet (context i) t.sign t.band a uv.1 z *
          complexIndependentJet uv.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues a) hlast)).value
              (ordinaryProjection y)) ((T.test i).input z)).sum

/-- The nonterminal input subexpression has precisely the input's source-truncation remainder. -/
theorem frameSubNonterminalRemainderJet_input (i : ι) (t : TransitionRequest m)
    (h : t.band.val + 1 < m) (e : Fin s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
    (hchild : ∀ a ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues a),
      FrameFringeOperandRequested X t h β)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).domain) :
    frameSubNonterminalRemainderJet A X O hXO T context source bands i t h (.input e)
      (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z =
      transitionRemainderJet (source e i) t
        (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms word z := by
  unfold frameSubNonterminalRemainderJet transitionRemainderJet
  rw [frameSubBandEvaluation_input_jet]
  rw [← Finset.sum_attach (sourcePrefixTruncation (A.core e).tree t.sign t.band
    t.prefixValues t.budget).terms]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply list_sum_congr
  intro uv _
  rw [frameSubFringeEvaluation_input_jet]
  exact congrArg₂ (· * ·)
    (frameInput_transitionWeightJet A X O hXO T context source bands e i t.sign t.band
      a.1 uv.1 hz).symm rfl

/-- Constant subexpressions have zero nonterminal source remainder. -/
theorem frameSubNonterminalRemainderJet_constant
    (i : ι) (t : TransitionRequest m) (h : t.band.val + 1 < m) (c : ℂ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
    (hchild : ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues a),
      FrameFringeOperandRequested X t h β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    frameSubNonterminalRemainderJet A X O hXO T context source bands i t h (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).terms hparent hchild word z = 0 := by
  have hterms : (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms = {0} := by
    ext a
    rw [(sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).exact_terms]
    have hcut : 0 < (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).cutoff :=
      sourcePrefixTruncation_positive _ _ _ _ _
    have hch : a ∈ (polyRawFamily A (.constant c)).tree.children t.sign t.band t.prefixValues ↔ a = 0 :=
      Iff.rfl
    rw [hch, Finset.mem_singleton]
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, ha ▸ hcut⟩⟩
  unfold frameSubNonterminalRemainderJet
  rw [frameSubBandEvaluation_constant_jet]
  have hsum :
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
          t.prefixValues t.budget).terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band a.1 qp.1 z *
            (frameSubFringeEvaluation A X O hXO T source context bands i t h
              (.constant c) (Fin.snoc t.prefixValues a.1) (hchild a.1 a.2)).jet qp.2 z).sum =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
          t.prefixValues t.budget).terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band a qp.1 z *
            (if qp.2 = [] then (if (Fin.snoc t.prefixValues a : Space (t.band.val + 1)) = 0 then c else 0) else 0)).sum := by
    rw [← Finset.sum_attach (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms]
    rfl
  rw [hsum, hterms, Finset.sum_singleton,
    wordSplits_transitionWeightJet_zero (context i) t.sign t.band word z
      (fun u => if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)]
  have hsnoc : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h0
      funext i
      have hi : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) i.castSucc = (0 : ℝ) :=
        congrFun h0 i.castSucc
      simpa using hi
    · intro h0
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h0 j
        simpa using hj
  simp only [hsnoc, sub_self]

/-- Constant subexpressions have zero terminal source remainder. -/
theorem frameSubTerminalRemainderJet_constant
    (i : ι) (t : TransitionRequest m) (hlast : t.band.val + 1 = m) (c : ℂ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).terms hparent word z = 0 := by
  have hterms : (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms = {0} := by
    ext a
    rw [(sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).exact_terms]
    have hcut : 0 < (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).cutoff :=
      sourcePrefixTruncation_positive _ _ _ _ _
    have hch : a ∈ (polyRawFamily A (.constant c)).tree.children t.sign t.band t.prefixValues ↔ a = 0 :=
      Iff.rfl
    rw [hch, Finset.mem_singleton]
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, ha ▸ hcut⟩⟩
  unfold frameSubTerminalRemainderJet
  rw [frameSubBandEvaluation_constant_jet, hterms, Finset.sum_singleton]
  have hval : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A (.constant c) t.sign
      (castLeaf (PacketLabel.child t.band t.prefixValues 0) hlast)).value
      (ordinaryProjection y)) =
      fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0 := by
    funext y
    rw [polyTerminalCoefficient_constant_value]
    simp only [castLeaf_eq_zero_iff (PacketLabel.child t.band t.prefixValues 0) hlast]
    rfl
  rw [hval]
  have hjet : ∀ u : List (ComplexDerivativeSlot (n + k)),
      complexIndependentJet u
        (fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0)
        ((T.test i).input z) =
      if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0 := by
    intro u
    by_cases hu : u = []
    · subst hu
      rfl
    · rw [ite_eq_right hu]
      exact complexIndependentJet_const u _ ((T.test i).input z) hu
  have hcongr :
      ((wordSplits word).map fun qp =>
        transitionWeightJet (context i) t.sign t.band 0 qp.1 z *
          complexIndependentJet qp.2
            (fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0)
            ((T.test i).input z)) =
      ((wordSplits word).map fun qp =>
        transitionWeightJet (context i) t.sign t.band 0 qp.1 z *
          (if qp.2 = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)) := by
    apply List.map_congr_left
    intro qp _
    rw [hjet qp.2]
  rw [hcongr,
    wordSplits_transitionWeightJet_zero (context i) t.sign t.band word z
      (fun u => if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)]
  have hsnoc : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h0
      funext i
      have hi : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) i.castSucc = (0 : ℝ) :=
        congrFun h0 i.castSucc
      simpa using hi
    · intro h0
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h0 j
        simpa using hj
  simp only [hsnoc, sub_self]

end Hilbert16.FramePolynomial
