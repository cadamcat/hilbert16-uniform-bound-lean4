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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateLargeCutoff
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateValues
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform actual argument errors for the root rate exponential -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite root sum inherits the completed contributing rate estimates,
with one threshold and prefactor before all family members and common rooms. -/
theorem rootRateArgument_error_uniform_of_source_count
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
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (hdepth : M ≤ max 0 t.budget + displayedTransitionDepth C γ t)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (epsilon : ℝ) (heps : 0 < epsilon)
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) :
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
        SubJetBound (fun x => positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room x -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rootRateArgument F Kd M τ))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro Kd
  let J := {l : Fin m // t.band < l ∧ τ.rate l ≠ 0}
  have hqs := fun q : J => activeRateDifference_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hdepth hside
    q.val (BandExpansion.ActiveRate.root q.val q.property.1 q.property.2) epsilon heps hgap
  choose Hq Dq hDq hHq hq using hqs
  let H : RateThreshold m := ⟨(Finset.univ.toList : List J).flatMap fun q => (Hq q).comparisons⟩
  let Dsum := ∑ q : J, Dq q
  let Dr := (∑ l ∈ Finset.univ.filter (t.band < ·), ‖(τ.rate l : ℂ)‖) * Dsum
  have hDsum : 0 ≤ Dsum := Finset.sum_nonneg fun q _ => hDq q
  refine ⟨H, Dr, mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hDsum, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, he⟩ := List.mem_flatMap.mp he
    exact hHq q e he
  · intro idx word hw z hz hb hr s hs hxs terms S hSlift hxS hD
    have hrq : ∀ q : J, (Hq q).Ready (A.test idx).path z.re := by
      intro q e he
      exact hr e (List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), he⟩)
    have hdiff : ∀ l, t.band < l → τ.rate l ≠ 0 → SubJetBound
        (fun x => s.scaleValue l x - S.room.scaleValue l x -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateDifference F Kd M l))
        ((A.test idx).input z) word
        (Dsum * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
          (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
      intro l hl hc
      let q : J := ⟨l, hl, hc⟩
      have hh := hq q idx word hw z hz hb (hrq q) s hs hxs terms S hSlift hxS hD
      exact hh.mono (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun q _ => hDq q) (Finset.mem_univ q)) (Real.exp_nonneg _))
    have hh := rootRateArgument_error_subJetBound hnext Kd
      (displayedTerms C γ t.sign t.band t.prefixValues) M τ s S hD ⟨hxs, hxS⟩ word _ hdiff
    exact hh.mono (le_of_eq (by dsimp [Dr]; ring))

end Hilbert16.ExponentialMonomial
