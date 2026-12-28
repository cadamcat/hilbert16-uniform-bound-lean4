import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundProductStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedProductBoundary
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Original positive multiplication boundaries at a common source allowance -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original scalar times suffix boundary is paid by the same
source count as the full positive expansion. -/
theorem backgroundProductBoundary_uniform_of_source_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (M : ℝ) (N0 : ℕ)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (hM : 0 < M) (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (pre : List (Fin m)) (l : Fin m) (ls : List (Fin m))
    (hsplit : List.finRange m = pre ++ l :: ls) :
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
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.backgroundFactor kids M τ l) *
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.backgroundProduct kids M τ ls) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.backgroundProduct kids M τ (l :: ls)))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨H, D, hD, hH, htail⟩ := nonterminalProductBoundary_of_factor_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext
    (BandExpansion.backgroundFactor kids M τ l) (BandExpansion.backgroundProduct kids M τ ls)
    (BandExpansion.backgroundFactor_scaleProducts kids M τ l)
    (BandExpansion.backgroundProduct_scaleProducts kids M τ ls)
    (BandExpansion.backgroundFactor_factorsWithin_deep kids M τ l _)
    (BandExpansion.backgroundProduct_factorsWithin_deep kids M τ ls _)
    M τ.factors.length (2 * N0 + 1)
    (BandExpansion.backgroundProduct_boundary_factor_count_le F kids M τ N0 hbound hM pre l ls hsplit)
    eta epsilon heta heps hside
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset
  simpa only [BandExpansion.backgroundProduct, List.foldr_cons, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using htail idx word hw z hz hb hr s hs hxs terms S hS hxS hDset

/-- The last original background times root rate boundary has the
same cost and keeps the same reserved parent allowance. -/
theorem positiveExpansionBoundary_uniform_of_source_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (M : ℝ) (N0 : ℕ)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (hM : 0 < M) (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    :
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
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.backgroundProduct kids M τ (List.finRange m)) *
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (TaylorSeries.expTrunc M (BandExpansion.rootRateArgument F kids M τ)) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.positiveExpansion F kids M τ))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  have hX := BandExpansion.rootRateArgument_factorsWithin_deep F kids M τ
    (displayedTerms C γ t.sign t.band t.prefixValues)
  obtain ⟨H, D, hD, hH, htail⟩ := nonterminalProductBoundary_of_factor_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext
    (BandExpansion.backgroundProduct kids M τ (List.finRange m))
    (TaylorSeries.expTrunc M (BandExpansion.rootRateArgument F kids M τ))
    (BandExpansion.backgroundProduct_scaleProducts kids M τ _)
    ((BandExpansion.rootRateArgument_scaleProducts F kids M τ).expTrunc M)
    (BandExpansion.backgroundProduct_factorsWithin_deep kids M τ _ _)
    ((TaylorSeries.factorsWithin_exponential _ _ hX).2.2 M)
    M τ.factors.length (2 * N0 + 1)
    (BandExpansion.positiveExpansion_boundary_factor_count_le F kids M τ N0 hbound hM)
    eta epsilon heta heps hside
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset
  simpa only [BandExpansion.positiveExpansion, BandExpansion.rootRateArgument,
    BandExpansion.backgroundProduct, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    htail idx word hw z hz hb hr s hs hxs terms S hS hxS hDset

end Hilbert16.ExponentialMonomial
