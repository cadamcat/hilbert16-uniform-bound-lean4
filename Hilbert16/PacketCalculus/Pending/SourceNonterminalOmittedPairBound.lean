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
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.SourcePairJetBounds
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourceProductOmittedGap
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductErrors
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Uniform nonterminal omitted source pair estimates -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
Take the band's pair-jet threshold and finite envelope V from
polySourceProduct_finite_bounds at its actual B and coefficient-product bound.
Every omitted pair has M+1<=a+c by rawProduct_omitted_source_gap. Both actual
factor memberships are polySourceProductFactors_mem. Apply the pair estimate
and the triangle inequality over ALL attached child pairs and parent fibers.
Each prefactor is at most V, each pair count at most V, and parent count at
most V. Thus V^3 is one nonnegative uniform constant. The retained branch is
zero. Preserve the threshold's original comparison-expression provenance.
-/
/-- The complete omitted-pair sum has uniform decay at the actual product budget.
Source: 04-calculus.tex:280–309. -/
theorem polySourceNonterminalOmittedPair_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (f g : PacketPolynomial s) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceNonterminalOmittedPairJet A p hsrc (E_base i) t ht hj f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hcomp, hpair⟩ :=
    polySourcePairJet_bound A p hsrc A_base E_base B_base K hG hside
  let Dpair := Real.exp (2 * polySourceChildGrowth A p R K)
  obtain ⟨V, hV, hfinite⟩ :=
    polySourceProduct_finite_bounds A.toPacketTuple p R B Dpair
  have hV0 : 0 ≤ V := by linarith
  refine ⟨H, V ^ 3, by positivity, hcomp, ?_⟩
  intro t ht hj α M hmul i word hword z hz hrB hrH
  let Parent := RawProductIndex (polyRawFamily A.toPacketTuple f)
    (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α
  let X : Parent → Finset ℝ := fun u =>
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree t.sign t.band
      u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
        t.sign t.band u.val.2 M)).terms
  let Y : Parent → Finset ℝ := fun u =>
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree t.sign t.band
      u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
        t.sign t.band u.val.1 M)).terms
  let outputTerms :=
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple (.mul f g)).tree
      t.sign t.band α M).terms
  let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-M * S)
  have hdecay : 0 ≤ decay := (Real.exp_pos _).le
  have hfiniteAt := hfinite t ht f g α M hmul
  have hparent : (Fintype.card Parent : ℝ) ≤ V := by
    simpa [Parent] using hfiniteAt.1
  have hcount (u : Parent) : ((X u).card : ℝ) * ((Y u).card : ℝ) ≤ V := by
    simpa [X, Y] using (hfiniteAt.2 u).1
  have hfactor (u : Parent) (a : X u) (c : Y u) :
      polySourcePairJetFactor F t.band (a.val + c.val) B Dpair word ≤ V := by
    simpa [X, Y] using
      (hfiniteAt.2 u).2 a.val a.property c.val c.property word hword
  have hterm (u : Parent) (a : X u) (c : Y u) :
      ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
        polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M hmul
          u a c word z‖ ≤ V * decay := by
    by_cases hmem : a.val + c.val ∈ outputTerms
    · simp [hmem]
      positivity
    · have hnot : a.val + c.val ∉
          (sourcePrefixTruncation (rawProductTree
            (polyRawFamily A.toPacketTuple f).tree
            (polyRawFamily A.toPacketTuple g).tree) t.sign t.band α M).terms := by
        simpa [polyRawFamily, outputTerms] using hmem
      have hgap := rawProduct_omitted_source_gap
        (polyRawFamily A.toPacketTuple f) (polyRawFamily A.toPacketTuple g)
        t.sign t.band α M u a.val a.property c.val c.property hnot
      have hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      have hf : (f, u.val.1,
          sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band
            u.val.2 M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
            t.prefixValues t.budget := by
        simpa [sourceFactorBudget] using hfac.1
      have hg : (g, u.val.2,
          sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band
            u.val.1 M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
            t.prefixValues t.budget := by
        simpa [sourceFactorBudget] using hfac.2
      have hpairAt := hpair t ht hj f u.val.1
        (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band
          u.val.2 M) hf a.val a.property
        g u.val.2
        (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band
          u.val.1 M) hg c.val c.property M hgap i word hword z hz hrB hrH
      have hpairBound :
          ‖polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
              hmul u a c word z‖ ≤
            polySourcePairJetFactor F t.band (a.val + c.val) B
              (Real.exp (2 * polySourceChildGrowth A p R K)) word * decay := by
        simpa [polySourceNonterminalProductPairJet, S, decay] using hpairAt
      have hfactor' :
          polySourcePairJetFactor F t.band (a.val + c.val) B
              (Real.exp (2 * polySourceChildGrowth A p R K)) word ≤ V := by
        simpa [Dpair] using hfactor u a c
      have hpairUniform :
          ‖polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
              hmul u a c word z‖ ≤ V * decay := by
        calc
          _ ≤ polySourcePairJetFactor F t.band (a.val + c.val) B
                (Real.exp (2 * polySourceChildGrowth A p R K)) word * decay := hpairBound
          _ ≤ V * decay := mul_le_mul_of_nonneg_right hfactor' hdecay
      simpa [hmem] using hpairUniform
  have hcsum (u : Parent) (a : X u) :
      (∑ c ∈ (Y u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
          polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
            hmul u a c word z‖) ≤ ((Y u).card : ℝ) * (V * decay) := by
    calc
      _ ≤ ∑ c ∈ (Y u).attach, V * decay :=
        Finset.sum_le_sum fun c hc => hterm u a c
      _ = ((Y u).card : ℝ) * (V * decay) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hchildSum (u : Parent) :
      (∑ a ∈ (X u).attach, ∑ c ∈ (Y u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
          polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
            hmul u a c word z‖) ≤ V ^ 2 * decay := by
    calc
      _ ≤ ∑ a ∈ (X u).attach, ((Y u).card : ℝ) * (V * decay) :=
        Finset.sum_le_sum fun a ha => hcsum u a
      _ = ((X u).card : ℝ) * ((Y u).card : ℝ) * (V * decay) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ V ^ 2 * decay := by
        calc
          _ = (((X u).card : ℝ) * ((Y u).card : ℝ)) * (V * decay) := by ring
          _ ≤ V * (V * decay) :=
            mul_le_mul_of_nonneg_right (hcount u) (mul_nonneg hV0 hdecay)
          _ = V ^ 2 * decay := by ring
  have hparentSum :
      (∑ u : Parent, ∑ a ∈ (X u).attach, ∑ c ∈ (Y u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
          polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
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
  dsimp [polySourceNonterminalOmittedPairJet]
  calc
    _ ≤ ∑ u : Parent, ‖∑ a ∈ (X u).attach, ∑ c ∈ (Y u).attach,
          if a.val + c.val ∈ outputTerms then (0 : ℂ) else
            polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
              hmul u a c word z‖ := norm_sum_le _ _
    _ ≤ ∑ u : Parent, ∑ a ∈ (X u).attach, ‖∑ c ∈ (Y u).attach,
          if a.val + c.val ∈ outputTerms then (0 : ℂ) else
            polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
              hmul u a c word z‖ := by
      apply Finset.sum_le_sum
      intro u hu
      exact norm_sum_le _ _
    _ ≤ ∑ u : Parent, ∑ a ∈ (X u).attach, ∑ c ∈ (Y u).attach,
        ‖if a.val + c.val ∈ outputTerms then (0 : ℂ) else
            polySourceNonterminalProductPairJet A p hsrc (E_base i) t ht hj f g α M
              hmul u a c word z‖ := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro a ha
      exact norm_sum_le _ _
    _ ≤ V ^ 3 * decay := hparentSum
    _ = V ^ 3 * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      rfl

end Hilbert16.PacketCalculus.SourceAlgebra
