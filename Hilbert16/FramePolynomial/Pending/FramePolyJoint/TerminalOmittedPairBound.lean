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
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OmittedPairs
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalPairJetBounds
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourceProductOmittedGap
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Actual terminal omitted-pair estimates

Source: 04-calculus.tex:46–49,280–309; 03-separation.tex:142–155.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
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

include hsrc in
/-- Every actual omitted source pair has uniform decay at the original product budget. -/
theorem frameSourceTerminalOmittedPair_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context) (f g : PacketPolynomial s) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      CommonFar T H ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        Bctx.threshold.Ready (T.test i).path z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceTerminalOmittedPairJet A p R X O hXO T context i t ht hlast f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, D₀, hB, hD₀, hcomp, numeric, hpair⟩ :=
    frameTerminalPairJet_bound A p R X O hsrc hXO T context Bctx
  obtain ⟨V, hV, hcount⟩ :=
    polySourceProduct_finite_bounds A p R B (D₀ ^ 2)
  refine ⟨H, V ^ 3, pow_nonneg (le_trans (by norm_num) hV) 3, hcomp, numeric, ?_⟩
  intro t ht hlast α M hmul i word hword z hz hready hreadyH
  let U := RawProductIndex (polyRawFamily A f)
    (polyRawFamily A g) t.sign t.band.castSucc α
  let leftTerms := fun u : U =>
    (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band u.val.1
      (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)).terms.attach
  let rightTerms := fun u : U =>
    (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band u.val.2
      (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)).terms.attach
  let S := Real.exp (-M *
    (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Real.exp_nonneg _
  have hV0 : 0 ≤ V := le_trans (by norm_num) hV
  have hproduct := hcount t ht f g α M hmul
  have hFiberBound : (Fintype.card U : ℝ) ≤ V := by
    simpa [U] using hproduct.1
  have hterm (u : U)
      (a : {x : ℝ // x ∈ (sourcePrefixTruncation
        (polyRawFamily A f).tree t.sign t.band u.val.1
        (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)).terms})
      (c : {x : ℝ // x ∈ (sourcePrefixTruncation
        (polyRawFamily A g).tree t.sign t.band u.val.2
        (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)).terms}) :
      ‖(if a.val + c.val ∈ (sourcePrefixTruncation
          (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z)‖ ≤ V * S := by
    by_cases hret : a.val + c.val ∈ (sourcePrefixTruncation
        (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
    · simp [hret]
      exact mul_nonneg hV0 hS
    · have hfactorBound := (hproduct.2 u).2 a.val a.property c.val c.property word hword
      have hgap := rawProduct_omitted_source_gap
        (polyRawFamily A f) (polyRawFamily A g)
        t.sign t.band α M u a.val a.property c.val c.property hret
      have hfac := polySourceProductFactors_mem A t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      have hestimate := hpair t ht hlast f u.val.1
        (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
        hfac.1 a.val a.property g u.val.2
        (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
        hfac.2 c.val c.property M hgap i word hword z hz hready hreadyH
      have hjet :
          ‖polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
              f g α u a.val c.val word z‖ ≤
            polySourcePairJetFactor F t.band (a.val + c.val) B (D₀ ^ 2) word * S := by
        change ‖polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤
          polySourcePairJetFactor F t.band (a.val + c.val) B (D₀ ^ 2) word * S
          at hestimate
        exact hestimate
      simp [hret]
      calc
        ‖polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤
            polySourcePairJetFactor F t.band (a.val + c.val) B (D₀ ^ 2) word * S := hjet
        _ ≤ V * S := mul_le_mul_of_nonneg_right hfactorBound hS
  have hinner (u : U) :
      ‖∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
        if a.val + c.val ∈ (sourcePrefixTruncation
            (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤ V ^ 2 * S := by
    have hpairs' :
        ((leftTerms u).card : ℝ) * ((rightTerms u).card : ℝ) ≤ V := by
      simpa [leftTerms, rightTerms] using (hproduct.2 u).1
    calc
      ‖∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
          then (0 : ℂ) else
            polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
              f g α u a.val c.val word z‖ ≤
        ∑ a ∈ leftTerms u,
          ‖∑ c ∈ rightTerms u,
            if a.val + c.val ∈ (sourcePrefixTruncation
                (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
            then (0 : ℂ) else
              polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
                f g α u a.val c.val word z‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ leftTerms u, ((rightTerms u).card : ℝ) * (V * S) := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          ‖∑ c ∈ rightTerms u,
              if a.val + c.val ∈ (sourcePrefixTruncation
                  (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
              then (0 : ℂ) else
                polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
                  f g α u a.val c.val word z‖ ≤
            ∑ c ∈ rightTerms u,
              ‖if a.val + c.val ∈ (sourcePrefixTruncation
                    (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
                then (0 : ℂ) else
                  polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
                    f g α u a.val c.val word z‖ := norm_sum_le _ _
          _ ≤ ∑ c ∈ rightTerms u, (V * S) := by
            apply Finset.sum_le_sum
            intro c hc
            exact hterm u a c
          _ = ((rightTerms u).card : ℝ) * (V * S) := by simp
      _ = (((leftTerms u).card : ℝ) * ((rightTerms u).card : ℝ)) * (V * S) := by
        simp [mul_assoc]
      _ ≤ V * (V * S) :=
        mul_le_mul_of_nonneg_right hpairs' (mul_nonneg hV0 hS)
      _ = V ^ 2 * S := by ring
  change ‖∑ u : U, ∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
      if a.val + c.val ∈ (sourcePrefixTruncation
          (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
      then (0 : ℂ) else
        polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
          f g α u a.val c.val word z‖ ≤ V ^ 3 * S
  calc
    ‖∑ u : U, ∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
        if a.val + c.val ∈ (sourcePrefixTruncation
            (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤
      ∑ u : U, ‖∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
        if a.val + c.val ∈ (sourcePrefixTruncation
            (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A (context i) t.sign t.band hlast
            f g α u a.val c.val word z‖ := norm_sum_le _ _
    _ ≤ ∑ _u : U, V ^ 2 * S := by
      apply Finset.sum_le_sum
      intro u hu
      exact hinner u
    _ = (Fintype.card U : ℝ) * (V ^ 2 * S) := by simp
    _ ≤ V * (V ^ 2 * S) := mul_le_mul_of_nonneg_right hFiberBound (mul_nonneg (sq_nonneg V) hS)
    _ = V ^ 3 * S := by ring


end Hilbert16.FramePolynomial
