import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExpansionSmallCutoff
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExpansionUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Original positive expansion errors at every adjusted cutoff -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Both cutoff regimes share the same original source allowance and
reserved parent raw cost. No positive gap or separate analytic remainder
premise is required for the requested error estimate. -/
theorem positiveExpansion_error_uniform_of_source_count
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
    (eta : ℝ) (heta : 0 < eta)
    (hdepth : M ≤ max 0 t.budget + displayedTransitionDepth C γ t)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (epsilon : ℝ) (heps : 0 < epsilon) :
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
        SubJetBound (fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.positiveExpansion F kids M τ))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  by_cases hlarge : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M
  · let delta := min (epsilon / 2) ((M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) / 2)
    have hd : 0 < delta := lt_min (by linarith) (by linarith)
    have hde : delta ≤ epsilon := (min_le_left _ _).trans (by linarith)
    have hdgap : delta < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
      have hh := min_le_right (epsilon / 2) ((M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) / 2)
      change delta ≤ _ at hh
      linarith
    obtain ⟨H, D, hD, hH, hpositive⟩ := positiveExpansion_uniform_of_source_count
      C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound
      eta heta hlarge hdepth hside delta hd hdgap
    refine ⟨H, D, zero_le_one.trans hD, hH, ?_⟩
    intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset
    refine (hpositive idx word hw z hz hb hr s hs hxs terms S hS hxS hDset).2.2.mono ?_
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
    apply Real.exp_le_exp.mpr
    have hu := fringe_diagonal_real_nonneg idx t.sign t.band hz
    nlinarith
  · exact positiveExpansion_error_uniform_of_source_count_small C γ scaleCoeff scaleRep h_src A E B
      K hG t ht hnext τ M N0 hparent hbound eta heta (le_of_not_gt hlarge) hside epsilon heps

end Hilbert16.ExponentialMonomial
