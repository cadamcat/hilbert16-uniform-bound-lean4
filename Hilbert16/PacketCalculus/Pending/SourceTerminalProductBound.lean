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
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceTerminalFactorErrorBound
import Hilbert16.PacketCalculus.Pending.SourceTerminalOmittedPairBound
import Hilbert16.PacketCalculus.Pending.SourceTerminalProductRemainder
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductErrors
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Uniform terminal product source remainders -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–49,291–309.
Join the two actual error-sum thresholds and add their nonnegative constants.
Use the exact product remainder identity, unfold SourceProductErrors' two DATA
expressions and apply the norm triangle inequality and the two uniform bounds.
The terminal identity already uses the actual produced ordinary coefficient
domains. Do not rewrite any extra coefficient into an off-domain raw leaf jet.
-/
/-- Exact cancellation and the two error estimates give uniform decay for
every actual product source occurrence.
Source: 04-calculus.tex:46–49,291–309. -/
theorem polySourceTerminalProduct_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (f g : PacketPolynomial s)
    (Cf : PolySourceRemainderControl A p hsrc A_base E_base B_base f)
    (Cg : PolySourceRemainderControl A p hsrc A_base E_base B_base g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast
          (.mul f g) α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hf, Df, hDf, hexpf, hboundf⟩ :=
    polySourceTerminalFactorError_bound A p hsrc A_base E_base B_base f g Cf Cg
  obtain ⟨Ho, Do, hDo, hexpo, hboundo⟩ :=
    polySourceTerminalOmittedPair_bound A p hsrc A_base E_base B_base f g
  let H : RateThreshold m := ⟨Hf.comparisons ++ Ho.comparisons⟩
  refine ⟨H, Df + Do, add_nonneg hDf hDo, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hef | heo
    · exact hexpf e hef
    · exact hexpo e heo
  · intro t ht hlast α M hmul i word hword z hz hB hH
    have hHf : Hf.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inl he))
    have hHo : Ho.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inr he))
    have hfactor := hboundf t ht hlast α M hmul i word hword z hz hB hHf
    have homitted := hboundo t ht hlast α M hmul i word hword z hz hB.1.2 hHo
    have hrem := polySourceTerminalProduct_remainder A p hsrc A_base E_base
      t ht hlast f g α M hmul i word z (polyOperandBand_mem A.toPacketTuple A.evaluationMap p R Q
        hsrc (E_base i) t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) hB.2)
    calc
      ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast
          (.mul f g) α M hmul word z‖ =
        ‖polySourceTerminalFactorErrorJet A p hsrc (E_base i) t ht hlast
            f g α M hmul word z +
          polySourceTerminalOmittedPairJet A p hsrc (E_base i) t ht hlast
            f g α M hmul word z‖ := by
          rw [hrem]
          simp only [polySourceTerminalFactorErrorJet, polySourceTerminalOmittedPairJet]
      _ ≤ ‖polySourceTerminalFactorErrorJet A p hsrc (E_base i) t ht hlast
            f g α M hmul word z‖ +
          ‖polySourceTerminalOmittedPairJet A p hsrc (E_base i) t ht hlast
            f g α M hmul word z‖ := norm_add_le _ _
      _ ≤ Df * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Do * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add hfactor homitted
      _ = (Df + Do) * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        ring


end Hilbert16.PacketCalculus.SourceAlgebra
