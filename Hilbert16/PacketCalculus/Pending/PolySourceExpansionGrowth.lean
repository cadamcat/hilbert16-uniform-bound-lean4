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
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.Pending.PolySourceChildrenWeightedGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Growth of the finite source expansion at the exact support lower bound -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:291–309.
Take the actual B from polySourceChildren_weighted_growth and the finite
coefficient/count envelope from polySourceChild_finite_bounds. A retained a
is an original child, so childLowerBound_le and polySourceMargin_spec<=1 give
delta-a<=1-min 0(childLowerBound). The owning phase is nonnegative. Apply
the bound termwise and the norm triangle inequality over the attached finite
set; its cardinal and each prefactor are bounded by the same finite envelope.
Its square is one common constant. Keep the threshold and provenance.
-/
/-- The actual finite truncated source expansion has growth determined by
the lower child support, independently of an arbitrary raw-growth exponent.
Source: 04-calculus.tex:291–309. -/
theorem polySourceExpansion_growth
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α M).terms.attach,
          ((wordSplits word).map fun uv =>
            transitionWeightJet (E_base i) t.sign t.band a.1 uv.1 z *
              (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a.1 a.2).jet
                uv.2 z).sum‖ ≤
          D * Real.exp ((1 - min 0
              (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hH, hweighted⟩ :=
    polySourceChildren_weighted_growth A p hsrc A_base E_base B_base K hG hside
  obtain ⟨D, hD, hEnvelope⟩ :=
    polySourceChild_finite_bounds A.toPacketTuple p R B
      (polySourceChildGrowth A p R K)
  refine ⟨H, D * D,
    mul_nonneg (le_trans zero_le_one hD) (le_trans zero_le_one hD), hH, ?_⟩
  intro t ht hj q α M hq i word hw z hz hrB hrH
  let T := sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
    t.sign t.band α M
  have hcard : (T.terms.card : ℝ) ≤ D := (hEnvelope t ht q α M hq).1
  have hscale : 0 ≤
      (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    packetTestScale_nonneg (A_base.test i) t.sign t.band z hz.1
  have hmargin : polySourceMargin A.toPacketTuple p R ≤ 1 :=
    (polySourceMargin_spec A.toPacketTuple p R).2.1
  have hsum :
      (∑ a ∈ T.terms.attach,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (E_base i) t.sign t.band a.1 uv.1 z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a.1 a.2).jet
              uv.2 z).sum‖) ≤
        (T.terms.card : ℝ) *
          (D * Real.exp ((1 - min 0
            (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
    calc
      _ ≤ ∑ _a ∈ T.terms.attach,
          D * Real.exp ((1 - min 0
            (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        apply Finset.sum_le_sum
        intro a ha
        have hchild : a.1 ∈ (polyRawFamily A.toPacketTuple q).tree.children
            t.sign t.band α :=
          ((sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α M).exact_terms a.1).mp a.2 |>.1
        have hchildLower : childLowerBound (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α ≤ a.1 :=
          childLowerBound_le (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α hchild
        have hexponent : polySourceMargin A.toPacketTuple p R - a.1 ≤
            1 - min 0
              (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α) := by
          by_cases hlow : 0 ≤ childLowerBound
              (polyRawFamily A.toPacketTuple q).tree t.sign t.band α
          · rw [min_eq_left hlow]
            have ha0 : 0 ≤ a.1 := hlow.trans hchildLower
            linarith [hmargin]
          · rw [min_eq_right (le_of_not_ge hlow)]
            linarith [hmargin, hchildLower]
        have hfac0 : 0 ≤ polySourceChildWeightFactor F t.band a.1 B
            (polySourceChildGrowth A p R K) word := by
          unfold polySourceChildWeightFactor
          exact List.sum_nonneg fun uv huv => by
            obtain ⟨split, hsplit, rfl⟩ := List.mem_map.mp huv
            exact mul_nonneg
              (transitionWeightJetFactor_nonneg F t.band split.1 a.1 B
                (((m : ℝ) + 1) * Real.exp 1))
              (Real.exp_nonneg _)
        have hbound := (hEnvelope t ht q α M hq).2 a.1 a.2 word hw
        have hterm := hweighted t ht hj q α M hq a.1 a.2 i word hw z hz hrB hrH
        calc
          _ ≤ polySourceChildWeightFactor F t.band a.1 B
                (polySourceChildGrowth A p R K) word *
              Real.exp ((polySourceMargin A.toPacketTuple p R - a.1) *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := hterm
          _ ≤ polySourceChildWeightFactor F t.band a.1 B
                (polySourceChildGrowth A p R K) word *
              Real.exp ((1 - min 0
                (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexponent hscale)) hfac0
          _ ≤ D * Real.exp ((1 - min 0
                (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
              mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
      _ = (T.terms.card : ℝ) *
          (D * Real.exp ((1 - min 0
            (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
        simp
  change ‖∑ a ∈ T.terms.attach,
      ((wordSplits word).map fun uv =>
        transitionWeightJet (E_base i) t.sign t.band a.1 uv.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a.1 a.2).jet
            uv.2 z).sum‖ ≤ _
  calc
    _ ≤ ∑ a ∈ T.terms.attach,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (E_base i) t.sign t.band a.1 uv.1 z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a.1 a.2).jet
              uv.2 z).sum‖ := norm_sum_le _ _
    _ ≤ (T.terms.card : ℝ) *
        (D * Real.exp ((1 - min 0
          (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) := hsum
    _ ≤ D * (D * Real.exp ((1 - min 0
          (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (le_trans zero_le_one hD) (Real.exp_nonneg _))
    _ = (D * D) * Real.exp ((1 - min 0
          (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      ring

end Hilbert16.PacketCalculus.SourceAlgebra
