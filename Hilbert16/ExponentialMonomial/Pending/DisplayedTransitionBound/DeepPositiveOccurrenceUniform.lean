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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateSourceCutoff
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExpansionAllCutoffs
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceNaturalCountBound
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform positive errors over all original finite factor occurrences -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One threshold and constant control the positive error for every
original finite factor occurrence at its own residual cutoff. -/
theorem deepPositiveOccurrences_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (β a : ℝ) (ρ σ : TaylorTerm m (t.band.val + 1)),
      (β, ρ) ∈ BandExpansion.factorProduct
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ →
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (max 0 t.budget + 1 - τ.rate t.band - β) τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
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
        ∀ p ∈ BandExpansion.factorProduct kids τ,
        SubJetBound (fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.positiveExpansion F kids (max 0 t.budget + 1 - τ.rate t.band - p.1) τ))
          ((A.test idx).input z) word
          (D * Real.exp (-(max 0 t.budget + 1 - τ.rate t.band - p.1 -
            (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  let P := BandExpansion.factorProduct kids τ
  have hex (p : {q // q ∈ P}) := positiveExpansion_error_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ
    (max 0 t.budget + 1 - τ.rate t.band - p.1.1) N0 hparent
    (fun a σ hσ hc => hbound p.1.1 a p.1.2 σ p.2 hσ hc) eta heta
    (by
      have hd := deepFactorOccurrence_cutoff_depth C γ scaleCoeff scaleRep h_src A E B t ht
        τ hτ p.1.1 p.1.2 p.2
      linarith) hside epsilon heps
  choose Hs Ds hDs hHs herrors using hex
  let H : RateThreshold m := ⟨P.attach.flatMap fun p => (Hs p).comparisons⟩
  let D := (P.attach.map Ds).sum
  have hD : 0 ≤ D := List.sum_nonneg fun c hc => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact hDs p
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    obtain ⟨p, _, he⟩ := List.mem_flatMap.mp he
    exact hHs p e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset p hp
    let q : {p // p ∈ P} := ⟨p, hp⟩
    have hq : q ∈ P.attach := List.mem_attach P q
    have hrq : (Hs q).Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_flatMap.mpr ⟨q, hq, he⟩)
    have hle : Ds q ≤ D := List.single_le_sum (fun c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      exact hDs v) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact (herrors q idx word hw z hz hb hrq s hs hxs terms S hS hxS hDset).mono
      (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))

end Hilbert16.ExponentialMonomial
