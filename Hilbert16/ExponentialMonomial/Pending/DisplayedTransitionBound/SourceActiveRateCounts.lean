import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateFactorCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceNaturalCountBound
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Original source counts for all contributing internal rate boundaries -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One natural source count controls all retained positive terms and all
nonzero internal multiplication boundaries on contributing rate paths.
The chosen count precedes every actual factor witness and rate node. -/
theorem displayedSource_activeRate_count_bounds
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
      ∀ (β : ℝ) (ρ : TaylorTerm m (t.band.val + 1)),
        (β, ρ) ∈ BandExpansion.factorProduct
          (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ →
        let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
        let M := max 0 t.budget + 1 - τ.rate t.band - β
        (∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
          (a, σ) ∈ BandExpansion.positiveExpansion F Kd M τ → σ.coeff ≠ 0 →
          τ.factors.length + σ.factors.length ≤ N0) ∧
        (∀ (l : Fin m), BandExpansion.ActiveRate F τ l → l ∉ Set.range F.freeNode →
          ∀ (N : ℕ) (p : ℝ × TaylorTerm m (t.band.val + 1)),
            p ∈ TaylorSeries.mul (TaylorSeries.powTrunc M (BandExpansion.rateArgument F Kd M l) N)
              (BandExpansion.rateArgument F Kd M l) → p.2.coeff ≠ 0 →
            τ.factors.length + p.2.factors.length ≤ 2 * N0 + 1) := by
  obtain ⟨N0, hN0, hparent, hall⟩ := displayedSource_natural_factor_count_bound C γ scaleCoeff scaleRep
    h_src A E B t ht hnext hword τ hτ hc
  refine ⟨N0, hN0, hparent, ?_⟩
  intro β ρ hρ Kd M
  have hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F Kd M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0 := by
    intro a σ hσ hσc
    have ha : a < M := of_decide_eq_true (List.mem_filter.mp hσ).2
    have hret : β + a + τ.rate t.band < max 0 t.budget + 1 := by dsimp [M] at ha; linarith
    exact hall M β a ρ σ hρ hσ hσc hret
  refine ⟨hbound, ?_⟩
  intro l hl hfree N p hp hpc
  exact BandExpansion.activeRate_boundary_factor_count_le F Kd M τ N0 hbound hparent l hl hfree N p hp hpc

end Hilbert16.ExponentialMonomial
