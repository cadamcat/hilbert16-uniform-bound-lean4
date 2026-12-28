import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourceProductOmittedGap
import Hilbert16.PacketCalculus.Pending.TerminalPairJetBounds
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductErrors
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Uniform terminal omitted source pair estimates -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–49,280–309.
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
Source: 04-calculus.tex:46–49,280–309. -/
theorem polySourceTerminalOmittedPair_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (f g : PacketPolynomial s) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        B_base.threshold.Ready (A_base.test i).path z.re →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceTerminalOmittedPairJet A p hsrc (E_base i) t ht hlast f g α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, D₀, hB, hD₀, hcomp, hpair⟩ :=
    polyTerminalPairJet_bound A p hsrc A_base E_base B_base
  obtain ⟨V, hV, hcount⟩ :=
    polySourceProduct_finite_bounds A.toPacketTuple p R B (D₀ ^ 2)
  refine ⟨H, V ^ 3, pow_nonneg (le_trans (by norm_num) hV) 3, hcomp, ?_⟩
  intro t ht hlast α M hmul i word hword z hz hready hreadyH
  let U := RawProductIndex (polyRawFamily A.toPacketTuple f)
    (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α
  let leftTerms := fun u : U =>
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1
      (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)).terms.attach
  let rightTerms := fun u : U =>
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2
      (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)).terms.attach
  let S := Real.exp (-M *
    (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Real.exp_nonneg _
  have hV0 : 0 ≤ V := le_trans (by norm_num) hV
  have hproduct := hcount t ht f g α M hmul
  have hFiberBound : (Fintype.card U : ℝ) ≤ V := by
    simpa [U] using hproduct.1
  have hterm (u : U)
      (a : {x : ℝ // x ∈ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1
        (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)).terms})
      (c : {x : ℝ // x ∈ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2
        (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)).terms}) :
      ‖(if a.val + c.val ∈ (sourcePrefixTruncation
          (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z)‖ ≤ V * S := by
    by_cases hret : a.val + c.val ∈ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
    · simp [hret]
      exact mul_nonneg hV0 hS
    · have hfactorBound := (hproduct.2 u).2 a.val a.property c.val c.property word hword
      have hgap := rawProduct_omitted_source_gap
        (polyRawFamily A.toPacketTuple f) (polyRawFamily A.toPacketTuple g)
        t.sign t.band α M u a.val a.property c.val c.property hret
      have hfac := polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
        t.prefixValues α t.budget M hmul u
      have hestimate := hpair t ht hlast f u.val.1
        (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
        hfac.1 a.val a.property g u.val.2
        (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
        hfac.2 c.val c.property M hgap i word hword z hz hready hreadyH
      have hjet :
          ‖polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
              f g α u a.val c.val word z‖ ≤
            polySourcePairJetFactor F t.band (a.val + c.val) B (D₀ ^ 2) word * S := by
        simpa [polySourceTerminalProductPairJet, S] using hestimate
      simp [hret]
      calc
        ‖polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤
            polySourcePairJetFactor F t.band (a.val + c.val) B (D₀ ^ 2) word * S := hjet
        _ ≤ V * S := mul_le_mul_of_nonneg_right hfactorBound hS
  have hinner (u : U) :
      ‖∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
        if a.val + c.val ∈ (sourcePrefixTruncation
            (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤ V ^ 2 * S := by
    have hpairs' :
        ((leftTerms u).card : ℝ) * ((rightTerms u).card : ℝ) ≤ V := by
      simpa [leftTerms, rightTerms] using (hproduct.2 u).1
    calc
      ‖∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
          then (0 : ℂ) else
            polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
              f g α u a.val c.val word z‖ ≤
        ∑ a ∈ leftTerms u,
          ‖∑ c ∈ rightTerms u,
            if a.val + c.val ∈ (sourcePrefixTruncation
                (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
            then (0 : ℂ) else
              polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
                f g α u a.val c.val word z‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ leftTerms u, ((rightTerms u).card : ℝ) * (V * S) := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          ‖∑ c ∈ rightTerms u,
              if a.val + c.val ∈ (sourcePrefixTruncation
                  (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
              then (0 : ℂ) else
                polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
                  f g α u a.val c.val word z‖ ≤
            ∑ c ∈ rightTerms u,
              ‖if a.val + c.val ∈ (sourcePrefixTruncation
                    (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
                then (0 : ℂ) else
                  polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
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
          (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
      then (0 : ℂ) else
        polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
          f g α u a.val c.val word z‖ ≤ V ^ 3 * S
  calc
    ‖∑ u : U, ∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
        if a.val + c.val ∈ (sourcePrefixTruncation
            (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z‖ ≤
      ∑ u : U, ‖∑ a ∈ leftTerms u, ∑ c ∈ rightTerms u,
        if a.val + c.val ∈ (sourcePrefixTruncation
            (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
        then (0 : ℂ) else
          polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z‖ := norm_sum_le _ _
    _ ≤ ∑ _u : U, V ^ 2 * S := by
      apply Finset.sum_le_sum
      intro u hu
      exact hinner u
    _ = (Fintype.card U : ℝ) * (V ^ 2 * S) := by simp
    _ ≤ V * (V ^ 2 * S) := mul_le_mul_of_nonneg_right hFiberBound (mul_nonneg (sq_nonneg V) hS)
    _ = V ^ 3 * S := by ring

end Hilbert16.PacketCalculus.SourceAlgebra
