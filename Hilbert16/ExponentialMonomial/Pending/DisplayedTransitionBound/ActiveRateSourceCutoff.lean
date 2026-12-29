import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceNaturalCountBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateLargeCutoff
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CoupledSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorMinimum
/-! # Actual contributing rate approximations at the displayed source guard -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The adjusted positive cutoff from each actual factor occurrence lies
at least one unit below the original deep background precision. -/
theorem deepFactorOccurrence_cutoff_depth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (β : ℝ) (ρ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ) :
    max 0 t.budget + 1 - τ.rate t.band - β + 1 ≤
      max 0 t.budget + displayedTransitionDepth C γ t := by
  have hβ := BandExpansion.factors_lowerBound _ _
    (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht) τ.factors (β, ρ) hρ
  have hd := displayedTerm_sourceDepth C γ t τ hτ
  have ht := min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ)
  unfold coreKidShift at hd
  unfold termLower at hd ht
  linarith

end Hilbert16.ExponentialMonomial
