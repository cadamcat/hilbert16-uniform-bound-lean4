import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundBoundaryCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepPositiveOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A common natural raw-factor budget from the original source request -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The floor of the actual source constant pays every retained nonzero
positive occurrence at every formal cutoff. The bound is chosen before the
factor witness, exponent, or positive term, and includes the parent count. -/
theorem displayedSource_natural_factor_count_bound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) :
    ∃ N0 : ℕ,
      (N0 : ℝ) ≤ displayedRequestConst F C γ
        (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives ∧
      τ.factors.length ≤ N0 ∧
      ∀ (M β a : ℝ) (ρ σ : TaylorTerm m (t.band.val + 1)),
        (β, ρ) ∈ BandExpansion.factorProduct
          (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ →
        (a, σ) ∈ BandExpansion.positiveExpansion F
          (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ →
        σ.coeff ≠ 0 → β + a + τ.rate t.band < max 0 t.budget + 1 →
        τ.factors.length + σ.factors.length ≤ N0 := by
  let a0 := displayedRequestConst F C γ
    (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
  refine ⟨Nat.floor a0, ?_, ?_, ?_⟩
  · exact (Nat.le_floor_iff (displayedRequestConst_nonneg F C γ _ _)).mp le_rfl
  · exact Nat.le_floor (displayedSource_parent_factor_count_le C γ scaleCoeff R t ht hword τ hτ hc)
  · intro M β a ρ σ hρ hσ hσc hret
    apply Nat.le_floor
    simpa only [Nat.cast_add] using retainedDeepPositive_factor_count_le_source C γ scaleCoeff scaleRep
      h_src A E B t ht hnext hword τ hτ hc M β a ρ σ hρ hσ hσc hret

end Hilbert16.ExponentialMonomial
