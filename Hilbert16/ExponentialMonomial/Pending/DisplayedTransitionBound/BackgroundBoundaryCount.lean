import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepAtlasOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExpansionSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveCoefficientCongruence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.AtlasOccurrenceTransfer
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorOccurrence
/-! # Original source counts for scalar background multiplication boundaries -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original nonzero parent occurrence is already counted by the
same source request that contains its transition children. -/
theorem displayedSource_parent_factor_count_le
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) :
    (τ.factors.length : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives := by
  exact (displayedTerm_factor_count_le F C γ t.sign t.band t.prefixValues τ hτ hc).trans
    (displayedTermConst_le_request F C γ
      (displayedSourceChildRequest_parent_mem F C γ scaleCoeff R t ht) hword)

end Hilbert16.ExponentialMonomial
