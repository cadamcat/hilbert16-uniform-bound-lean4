import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ChildPairWeights
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Finite jet bounds for actual omitted source pairs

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

variable (Cinput : Fin s → ℝ)
  (hG : ∀ e, PacketLabelGrowth
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))

local notation "ChildK" => frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|)

private theorem sourcePair_list_sum_mul_right {α : Type} (L : List α)
    (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, add_mul]

include hG in
/-- Every differentiated allocation of an actual pair has target-budget decay. -/
theorem frameSourcePairJet_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (hf : (f, α, Mf) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (hg : (g, β, Mg) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
          t.sign t.band β Mg).terms)
        (M : ℝ) (_hgap : M + 1 ≤ a + c) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖polySourceWeightedPairJet (context i) t.sign t.band (a + c)
            (fun u => (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
              t ht hj f α Mf hf a ha).jet u z)
            (fun v => (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
              t ht hj g β Mg hg c hc).jet v z) word z‖ ≤
          polySourcePairJetFactor F t.band (a + c) B
            (Real.exp (2 * ChildK)) word *
              Real.exp (-M *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hH, hpair⟩ :=
    frameSourceChildPair_weighted_bound A p R X O hsrc hXO T context source bands Cinput hG Bctx hside
  refine ⟨H, B, hB, hH, ?_⟩
  intro t ht hj f α Mf hf a ha g β Mg hg c hc M hgap i word hword z hz nextD hbaseReady hReady
  let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hterm : ∀ uv ∈ wordSplits word, ∀ vw ∈ wordSplits uv.2,
      ‖transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
          ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet
              vw.1 z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet
              vw.2 z)‖ ≤
        (transitionWeightJetFactor F t.band uv.1 (a + c) B
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (2 * ChildK)) * Real.exp (-M * S) := by
    intro uv huv vw hvw
    have hsubOuter := wordSplits_sublist word uv huv
    have hsubInner := wordSplits_sublist uv.2 vw hvw
    exact hpair t ht hj f α Mf hf a ha g β Mg hg c hc M hgap i
      uv.1 vw.1 vw.2
      (R.derivatives_sublist word hword uv.1 hsubOuter.1)
      (R.derivatives_sublist word hword vw.1 (hsubInner.1.trans hsubOuter.2))
      (R.derivatives_sublist word hword vw.2 (hsubInner.2.trans hsubOuter.2))
      z hz nextD hbaseReady hReady
  change ‖((wordSplits word).map fun uv =>
      ((wordSplits uv.2).map fun vw =>
        transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
          ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet
              vw.1 z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet
              vw.2 z)).sum).sum‖ ≤ _
  calc
    _ ≤ ((wordSplits word).map fun uv =>
        ‖((wordSplits uv.2).map fun vw =>
          transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
            ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet
                vw.1 z *
              (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet
                vw.2 z)).sum‖).sum := norm_list_sum_le_map _ _
    _ ≤ ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          ‖transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
              ((frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj f α Mf hf a ha).jet
                  vw.1 z *
                (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj g β Mg hg c hc).jet
                  vw.2 z)‖).sum).sum := by
          apply List.sum_le_sum
          intro uv huv
          exact norm_list_sum_le_map _ _
    _ ≤ ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          (transitionWeightJetFactor F t.band uv.1 (a + c) B
              (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (2 * ChildK)) * Real.exp (-M * S)).sum).sum := by
          apply List.sum_le_sum
          intro uv huv
          apply List.sum_le_sum
          intro vw hvw
          exact hterm uv huv vw hvw
    _ = polySourcePairJetFactor F t.band (a + c) B
          (Real.exp (2 * ChildK)) word * Real.exp (-M * S) := by
          simp only [polySourcePairJetFactor, sourcePair_list_sum_mul_right]


end Hilbert16.FramePolynomial
