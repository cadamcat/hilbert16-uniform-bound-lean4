import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CoupledSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceNaturalCountBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedPositiveUniform
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The weighted original positive approximation at the displayed side guard -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original source request and displayed side guard pay every finite
positive contribution, with one threshold before all family members. -/
theorem displayedFinitePositiveContribution_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x =>
          TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (S.valuation x) *
            TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.factorProduct kids τ) *
            Complex.exp (positiveRoomExponent hnext τ s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ))
          ((A.test idx).input z) word (D * Real.exp (-t.budget *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨N0, hN0, hparent, hcounts⟩ := displayedSource_natural_factor_count_bound
    C γ scaleCoeff scaleRep h_src A E B t ht hnext hword τ hτ hc
  let a := displayedRequestConst F C γ
    (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
  let Sside := displayedSideNeed F C γ scaleCoeff R K
  let etaR := 2 * (|K| + 1) / Sside
  let etaB := 2 * (a + 1) / Sside
  obtain ⟨hR, hB, hpaidR, hpaidB, hjoint⟩ :=
    displayedSideNeed_coupled_source_margin C γ scaleCoeff R K N0 hN0
  apply displayedFinitePositive_error_of_source_count C γ scaleCoeff scaleRep h_src A E B K hG
    t ht hnext τ hτ N0 hparent ?_ etaR etaB hR hB (hpaidR.trans hside) (hpaidB.trans hside) hjoint
  intro β a ρ σ hρ hσ hσc
  have ha : a < max 0 t.budget + 1 - τ.rate t.band - β :=
    of_decide_eq_true (List.mem_filter.mp hσ).2
  exact hcounts _ β a ρ σ hρ hσ hσc (by linarith)

end Hilbert16.ExponentialMonomial
