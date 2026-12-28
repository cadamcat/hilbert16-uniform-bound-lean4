import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.SourceChildPairWeighted
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Finite differentiated weighted source-pair bounds -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem sourcePair_list_sum_mul_right {α : Type} (L : List α)
    (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, add_mul]

/- Source: 04-calculus.tex:299–309.
Take the threshold and B from polySourceChildPair_weighted_bound. Expand
polySourceWeightedPairJet and apply the norm triangle inequality twice.
Every nested split word is a sublist of the requested word; use
wordSplits_sublist and R.derivatives_sublist to pass all three words to
the pointwise pair estimate. Factor out the same positive exponential.
The remaining double finite sum is EXACTLY polySourcePairJetFactor.
-/
/-- All differentiated allocations of one actual omitted source pair
have the same target-budget decay with their explicit finite prefactor.
Source: 04-calculus.tex:299–309. -/
theorem polySourcePairJet_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (hf : (f, α, Mf) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (hg : (g, β, Mg) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band β Mg).terms)
        (M : ℝ) (_hgap : M + 1 ≤ a + c) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceWeightedPairJet (E_base i) t.sign t.band (a + c)
            (fun u => (polySourceChildEvaluation A p hsrc (E_base i)
              t ht hj f α Mf hf a ha).jet u z)
            (fun v => (polySourceChildEvaluation A p hsrc (E_base i)
              t ht hj g β Mg hg c hc).jet v z) word z‖ ≤
          polySourcePairJetFactor F t.band (a + c) B
            (Real.exp (2 * polySourceChildGrowth A p R K)) word *
              Real.exp (-M *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hH, hpair⟩ :=
    polySourceChildPair_weighted_bound A p hsrc A_base E_base B_base K hG hside
  refine ⟨H, B, hB, hH, ?_⟩
  intro t ht hj f α Mf hf a ha g β Mg hg c hc M hgap i word hword z hz hbaseReady hReady
  let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hterm : ∀ uv ∈ wordSplits word, ∀ vw ∈ wordSplits uv.2,
      ‖transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
          ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet
              vw.1 z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet
              vw.2 z)‖ ≤
        (transitionWeightJetFactor F t.band uv.1 (a + c) B
            (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (2 * polySourceChildGrowth A p R K)) * Real.exp (-M * S) := by
    intro uv huv vw hvw
    have hsubOuter := wordSplits_sublist word uv huv
    have hsubInner := wordSplits_sublist uv.2 vw hvw
    exact hpair t ht hj f α Mf hf a ha g β Mg hg c hc M hgap i
      uv.1 vw.1 vw.2
      (R.derivatives_sublist word hword uv.1 hsubOuter.1)
      (R.derivatives_sublist word hword vw.1 (hsubInner.1.trans hsubOuter.2))
      (R.derivatives_sublist word hword vw.2 (hsubInner.2.trans hsubOuter.2))
      z hz hbaseReady hReady
  change ‖((wordSplits word).map fun uv =>
      ((wordSplits uv.2).map fun vw =>
        transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
          ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet
              vw.1 z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet
              vw.2 z)).sum).sum‖ ≤ _
  calc
    _ ≤ ((wordSplits word).map fun uv =>
        ‖((wordSplits uv.2).map fun vw =>
          transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
            ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet
                vw.1 z *
              (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet
                vw.2 z)).sum‖).sum := norm_list_sum_le_map _ _
    _ ≤ ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          ‖transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
              ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj f α Mf hf a ha).jet
                  vw.1 z *
                (polySourceChildEvaluation A p hsrc (E_base i) t ht hj g β Mg hg c hc).jet
                  vw.2 z)‖).sum).sum := by
          apply List.sum_le_sum
          intro uv huv
          exact norm_list_sum_le_map _ _
    _ ≤ ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          (transitionWeightJetFactor F t.band uv.1 (a + c) B
              (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (2 * polySourceChildGrowth A p R K)) * Real.exp (-M * S)).sum).sum := by
          apply List.sum_le_sum
          intro uv huv
          apply List.sum_le_sum
          intro vw hvw
          exact hterm uv huv vw hvw
    _ = polySourcePairJetFactor F t.band (a + c) B
          (Real.exp (2 * polySourceChildGrowth A p R K)) word * Real.exp (-M * S) := by
          simp only [polySourcePairJetFactor, sourcePair_list_sum_mul_right]

end Hilbert16.PacketCalculus.SourceAlgebra
