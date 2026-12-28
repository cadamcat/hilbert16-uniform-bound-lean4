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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OmittedPairs
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PairJetBounds
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourceProductOmittedGap
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Actual nonterminal omitted-pair estimates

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

include hG in
/-- Every actual omitted source pair has uniform decay at the original product budget. -/
theorem frameSourceNonterminalOmittedPair_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) (f g : PacketPolynomial s) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceNonterminalOmittedPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hcomp, hpair⟩ :=
    frameSourcePairJet_bound A p R X O hsrc hXO T context source bands Cinput hG Bctx hside
  let Dpair := Real.exp (2 * ChildK)
  obtain ⟨V, hV, hfinite⟩ :=
    polySourceProduct_finite_bounds A p R B Dpair
  have hV0 : 0 ≤ V := by linarith
  refine ⟨H, V ^ 3, by positivity, hcomp, ?_⟩
  intro t ht hj α M hmul i word hword z hz nextD hrB hrH
  let Parent := RawProductIndex (polyRawFamily A f)
    (polyRawFamily A g) t.sign t.band.castSucc α
  let leftTerms : Parent → Finset ℝ := fun u =>
    (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band
      u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
        t.sign t.band u.val.2 M)).terms
  let rightTerms : Parent → Finset ℝ := fun u =>
    (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band
      u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
        t.sign t.band u.val.1 M)).terms
  let outputTerms :=
    (sourcePrefixTruncation (polyRawFamily A (.mul f g)).tree
      t.sign t.band α M).terms
  let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-M * S)
  have hdecay : 0 ≤ decay := (Real.exp_pos _).le
  have hfiniteAt := hfinite t ht f g α M hmul
  have hparent : (Fintype.card Parent : ℝ) ≤ V := by
    simpa [Parent] using hfiniteAt.1
  have hcount (u : Parent) : ((leftTerms u).card : ℝ) * ((rightTerms u).card : ℝ) ≤ V := by
    simpa [leftTerms, rightTerms] using (hfiniteAt.2 u).1
  have hfactor (u : Parent) (a : leftTerms u) (c : rightTerms u) :
      polySourcePairJetFactor F t.band (a.val + c.val) B Dpair word ≤ V := by
    simpa [leftTerms, rightTerms] using
      (hfiniteAt.2 u).2 a.val a.property c.val c.property word hword
  have hterm (u : Parent) (a : leftTerms u) (c : rightTerms u) :
      ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
        frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M hmul
          u a c word z‖ ≤ V * decay := by
    by_cases hmem : a.val + c.val ∈ outputTerms
    · simp [hmem]
      positivity
    · have hnot : a.val + c.val ∉
          (sourcePrefixTruncation (rawProductTree
            (polyRawFamily A f).tree
            (polyRawFamily A g).tree) t.sign t.band α M).terms := by
        simpa [polyRawFamily, outputTerms] using hmem
      have hgap := rawProduct_omitted_source_gap
        (polyRawFamily A f) (polyRawFamily A g)
        t.sign t.band α M u a.val a.property c.val c.property hnot
      have hfac := polySourceProductFactors_mem A t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      have hf : (f, u.val.1,
          sourceFactorBudget (polyRawFamily A g).tree t.sign t.band
            u.val.2 M) ∈ polyTransitionSources A t.sign p t.band
            t.prefixValues t.budget := by
        simpa [sourceFactorBudget] using hfac.1
      have hg : (g, u.val.2,
          sourceFactorBudget (polyRawFamily A f).tree t.sign t.band
            u.val.1 M) ∈ polyTransitionSources A t.sign p t.band
            t.prefixValues t.budget := by
        simpa [sourceFactorBudget] using hfac.2
      have hpairAt := hpair t ht hj f u.val.1
        (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band
          u.val.2 M) hf a.val a.property
        g u.val.2
        (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band
          u.val.1 M) hg c.val c.property M hgap i word hword z hz nextD hrB hrH
      have hpairBound :
          ‖frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul u a c word z‖ ≤
            polySourcePairJetFactor F t.band (a.val + c.val) B
              (Real.exp (2 * ChildK)) word * decay := by
        simpa [frameSourceNonterminalProductPairJet, S, decay] using hpairAt
      have hfactor' :
          polySourcePairJetFactor F t.band (a.val + c.val) B
              (Real.exp (2 * ChildK)) word ≤ V := by
        simpa [Dpair] using hfactor u a c
      have hpairUniform :
          ‖frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul u a c word z‖ ≤ V * decay := by
        calc
          _ ≤ polySourcePairJetFactor F t.band (a.val + c.val) B
                (Real.exp (2 * ChildK)) word * decay := hpairBound
          _ ≤ V * decay := mul_le_mul_of_nonneg_right hfactor' hdecay
      simpa [hmem] using hpairUniform
  have hcsum (u : Parent) (a : leftTerms u) :
      (∑ c ∈ (rightTerms u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
          frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
            hmul u a c word z‖) ≤ ((rightTerms u).card : ℝ) * (V * decay) := by
    calc
      _ ≤ ∑ c ∈ (rightTerms u).attach, V * decay :=
        Finset.sum_le_sum fun c hc => hterm u a c
      _ = ((rightTerms u).card : ℝ) * (V * decay) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hchildSum (u : Parent) :
      (∑ a ∈ (leftTerms u).attach, ∑ c ∈ (rightTerms u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
          frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
            hmul u a c word z‖) ≤ V ^ 2 * decay := by
    calc
      _ ≤ ∑ a ∈ (leftTerms u).attach, ((rightTerms u).card : ℝ) * (V * decay) :=
        Finset.sum_le_sum fun a ha => hcsum u a
      _ = ((leftTerms u).card : ℝ) * ((rightTerms u).card : ℝ) * (V * decay) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ V ^ 2 * decay := by
        calc
          _ = (((leftTerms u).card : ℝ) * ((rightTerms u).card : ℝ)) * (V * decay) := by ring
          _ ≤ V * (V * decay) :=
            mul_le_mul_of_nonneg_right (hcount u) (mul_nonneg hV0 hdecay)
          _ = V ^ 2 * decay := by ring
  have hparentSum :
      (∑ u : Parent, ∑ a ∈ (leftTerms u).attach, ∑ c ∈ (rightTerms u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
          frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
            hmul u a c word z‖) ≤ V ^ 3 * decay := by
    calc
      _ ≤ ∑ u : Parent, V ^ 2 * decay :=
        Finset.sum_le_sum fun u hu => hchildSum u
      _ = (Fintype.card Parent : ℝ) * (V ^ 2 * decay) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ V ^ 3 * decay := by
        calc
          _ = (Fintype.card Parent : ℝ) * (V ^ 2 * decay) := rfl
          _ ≤ V * (V ^ 2 * decay) :=
            mul_le_mul_of_nonneg_right hparent (mul_nonneg (sq_nonneg V) hdecay)
          _ = V ^ 3 * decay := by ring
  dsimp [frameSourceNonterminalOmittedPairJet]
  calc
    _ ≤ ∑ u : Parent, ‖∑ a ∈ (leftTerms u).attach, ∑ c ∈ (rightTerms u).attach,
          if a.val + c.val ∈ outputTerms then (0 : ℂ) else
            frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul u a c word z‖ := norm_sum_le _ _
    _ ≤ ∑ u : Parent, ∑ a ∈ (leftTerms u).attach, ‖∑ c ∈ (rightTerms u).attach,
          if a.val + c.val ∈ outputTerms then (0 : ℂ) else
            frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul u a c word z‖ := by
      apply Finset.sum_le_sum
      intro u hu
      exact norm_sum_le _ _
    _ ≤ ∑ u : Parent, ∑ a ∈ (leftTerms u).attach, ∑ c ∈ (rightTerms u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
            frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul u a c word z‖ := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro a ha
      exact norm_sum_le _ _
    _ ≤ V ^ 3 * decay := hparentSum
    _ = V ^ 3 * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      rfl


end Hilbert16.FramePolynomial
