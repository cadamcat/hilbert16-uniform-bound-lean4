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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateArgumentDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeriesUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentStructure
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Bounded contributing formal rate arguments above the paid cutoff loss -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Above the paid boundary loss, repeated retained powers force enough
positive exponent to bound every requested jet of the formal argument.
One constant and threshold precede all members, points and common rooms. -/
theorem activeRateArgument_uniform_of_source_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (M : ℝ) (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (l : Fin m) (hl : BandExpansion.ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
    let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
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
        deepChildFactorSet Kd (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.rateArgument F Kd M l)) ((A.test idx).input z) word D := by
  intro Kd
  apply nonterminalScaleProductSeries_uniform_of_strict_cost C γ scaleCoeff scaleRep h_src A E B K hG
    t ht hnext (BandExpansion.rateArgument F Kd M l)
    (BandExpansion.rateArgument_positive F Kd M l)
    (BandExpansion.rateArgument_scaleProducts F Kd M l hl.later_than_band)
    (BandExpansion.rateArgument_factorsWithin_deep F Kd M l _)
    eta heta ?_ hside
  rintro ⟨a, σ⟩ hσ hσc
  exact BandExpansion.activeRate_argument_factor_cost_lt F Kd M τ N0 hparent hbound l hl hfree
    eta heta hM a σ hσ hσc

end Hilbert16.ExponentialMonomial
