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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildWeights
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansions
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Support growth of actual nonterminal source expansions

Source: 04-calculus.tex:291–309.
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

include hG in
/-- The actual finite source expansion grows at its exact support lower bound. -/
theorem frameSourceExpansion_growth
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖∑ a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
            t.sign t.band α M).terms.attach,
          ((wordSplits word).map fun uv =>
            transitionWeightJet (context i) t.sign t.band a.1 uv.1 z *
              (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a.1 a.2).jet
                uv.2 z).sum‖ ≤
          D * Real.exp ((1 - min 0
              (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hH, hweighted⟩ :=
    frameSourceChildren_weighted_growth A p R X O hsrc hXO T context source bands Cinput hG Bctx hside
  obtain ⟨D, hD, hEnvelope⟩ :=
    polySourceChild_finite_bounds A p R B
      (ChildK)
  refine ⟨H, D * D,
    mul_nonneg (le_trans zero_le_one hD) (le_trans zero_le_one hD), hH, ?_⟩
  intro t ht hj q α M hq i word hw z hz nextD hrB hrH
  let trunc := sourcePrefixTruncation (polyRawFamily A q).tree
    t.sign t.band α M
  have hcard : (trunc.terms.card : ℝ) ≤ D := (hEnvelope t ht q α M hq).1
  have hscale : 0 ≤
      (((T.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    packetTestScale_nonneg (T.test i) t.sign t.band z hz.1
  have hmargin : polySourceMargin A p R ≤ 1 :=
    (polySourceMargin_spec A p R).2.1
  have hsum :
      (∑ a ∈ trunc.terms.attach,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (context i) t.sign t.band a.1 uv.1 z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a.1 a.2).jet
              uv.2 z).sum‖) ≤
        (trunc.terms.card : ℝ) *
          (D * Real.exp ((1 - min 0
            (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
    calc
      _ ≤ ∑ _a ∈ trunc.terms.attach,
          D * Real.exp ((1 - min 0
            (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        apply Finset.sum_le_sum
        intro a ha
        have hchild : a.1 ∈ (polyRawFamily A q).tree.children
            t.sign t.band α :=
          ((sourcePrefixTruncation (polyRawFamily A q).tree
            t.sign t.band α M).exact_terms a.1).mp a.2 |>.1
        have hchildLower : childLowerBound (polyRawFamily A q).tree
            t.sign t.band α ≤ a.1 :=
          childLowerBound_le (polyRawFamily A q).tree
            t.sign t.band α hchild
        have hexponent : polySourceMargin A p R - a.1 ≤
            1 - min 0
              (childLowerBound (polyRawFamily A q).tree t.sign t.band α) := by
          by_cases hlow : 0 ≤ childLowerBound
              (polyRawFamily A q).tree t.sign t.band α
          · rw [min_eq_left hlow]
            have ha0 : 0 ≤ a.1 := hlow.trans hchildLower
            linarith [hmargin]
          · rw [min_eq_right (le_of_not_ge hlow)]
            linarith [hmargin, hchildLower]
        have hfac0 : 0 ≤ polySourceChildWeightFactor F t.band a.1 B
            (ChildK) word := by
          unfold polySourceChildWeightFactor
          exact List.sum_nonneg fun uv huv => by
            obtain ⟨split, hsplit, rfl⟩ := List.mem_map.mp huv
            exact mul_nonneg
              (transitionWeightJetFactor_nonneg F t.band split.1 a.1 B
                (((m : ℝ) + 1) * Real.exp 1))
              (Real.exp_nonneg _)
        have hbound := (hEnvelope t ht q α M hq).2 a.1 a.2 word hw
        have hterm := hweighted t ht hj q α M hq a.1 a.2 i word hw z hz nextD hrB hrH
        calc
          _ ≤ polySourceChildWeightFactor F t.band a.1 B
                (ChildK) word *
              Real.exp ((polySourceMargin A p R - a.1) *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := hterm
          _ ≤ polySourceChildWeightFactor F t.band a.1 B
                (ChildK) word *
              Real.exp ((1 - min 0
                (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexponent hscale)) hfac0
          _ ≤ D * Real.exp ((1 - min 0
                (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
              mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
      _ = (trunc.terms.card : ℝ) *
          (D * Real.exp ((1 - min 0
            (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
        simp
  change ‖∑ a ∈ trunc.terms.attach,
      ((wordSplits word).map fun uv =>
        transitionWeightJet (context i) t.sign t.band a.1 uv.1 z *
          (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a.1 a.2).jet
            uv.2 z).sum‖ ≤ _
  calc
    _ ≤ ∑ a ∈ trunc.terms.attach,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (context i) t.sign t.band a.1 uv.1 z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a.1 a.2).jet
              uv.2 z).sum‖ := norm_sum_le _ _
    _ ≤ (trunc.terms.card : ℝ) *
        (D * Real.exp ((1 - min 0
          (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) := hsum
    _ ≤ D * (D * Real.exp ((1 - min 0
          (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (le_trans zero_le_one hD) (Real.exp_nonneg _))
    _ = (D * D) * Real.exp ((1 - min 0
          (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      ring

end Hilbert16.FramePolynomial
