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
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceNonterminalFactorErrorBound
import Hilbert16.PacketCalculus.Pending.SourceNonterminalOmittedPairBound
import Hilbert16.PacketCalculus.Pending.SourceNonterminalProductRemainder
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductErrors
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Uniform nonterminal product source remainders -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–49,291–309.
Join the two actual error-sum thresholds and add their nonnegative constants.
Use the exact product remainder identity, unfold SourceProductErrors' two DATA
expressions and apply the norm triangle inequality and the two uniform bounds.
The owning fringe lies in the parent domain and fringe_overlap supplies the
next-band domain. Keep both actual deeper source budgets and original jets.
-/
/-- Exact cancellation and the two error estimates give uniform decay for
every actual product source occurrence.
Source: 04-calculus.tex:46–49,291–309. -/
theorem polySourceNonterminalProduct_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (f g : PacketPolynomial s)
    (Cf : PolySourceRemainderControl A p hsrc A_base E_base B_base f)
    (Cg : PolySourceRemainderControl A p hsrc A_base E_base B_base g) :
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
        ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj
          (.mul f g) α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hf, Df, hDf, hexpf, hfactor⟩ :=
    polySourceNonterminalFactorError_bound A p hsrc A_base E_base B_base K hG hside f g Cf Cg
  obtain ⟨Hp, Dp, hDp, hexpp, homitted⟩ :=
    polySourceNonterminalOmittedPair_bound A p hsrc A_base E_base B_base K hG hside f g
  refine ⟨⟨Hf.comparisons ++ Hp.comparisons⟩, Df + Dp, add_nonneg hDf hDp, ?_, ?_⟩
  · intro e he
    change e ∈ Hf.comparisons ++ Hp.comparisons at he
    rcases List.mem_append.mp he with hef | hep
    · exact hexpf e hef
    · exact hexpp e hep
  · intro t ht hj α M hmul i word hword z hz hB hH
    have hHf : Hf.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inl he))
    have hHp : Hp.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inr he))
    have hparent := polyOperandBand_mem A.toPacketTuple A.evaluationMap p R Q hsrc
      (E_base i) t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) hB.2
    have hnext := polyOperandFringe_mem A.toPacketTuple A.evaluationMap p R Q hsrc
      (E_base i) t.sign t.band hz hB.2
    have hid := polySourceNonterminalProduct_remainder A p hsrc (E_base i)
      t ht hj f g α M hmul word z hparent hnext
    have hf := hfactor t ht hj α M hmul i word hword z hz hB hHf
    have hp := homitted t ht hj α M hmul i word hword z hz hB hHp
    calc
      ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj
          (.mul f g) α M hmul word z‖ =
        ‖polySourceNonterminalFactorErrorJet A p hsrc (E_base i) t ht hj f g α M
            hmul word z +
          polySourceNonterminalOmittedPairJet A p hsrc (E_base i) t ht hj f g α M
            hmul word z‖ := by
          rw [hid]
          rfl
      _ ≤ ‖polySourceNonterminalFactorErrorJet A p hsrc (E_base i) t ht hj f g α M
            hmul word z‖ +
          ‖polySourceNonterminalOmittedPairJet A p hsrc (E_base i) t ht hj f g α M
            hmul word z‖ := norm_add_le _ _
      _ ≤ Df * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Dp * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add hf hp
      _ = (Df + Dp) * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        ring


end Hilbert16.PacketCalculus.SourceAlgebra
