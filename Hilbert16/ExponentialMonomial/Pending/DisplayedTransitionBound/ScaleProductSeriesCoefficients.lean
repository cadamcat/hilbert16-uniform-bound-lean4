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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductUniform
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Uniform bounds for all original positive coefficient occurrences -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One finite sum of constants controls all coefficient occurrences;
each occurrence keeps its own raw factor count in the exponent. -/
theorem nonterminalScaleProductCoefficients_subJetBound_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (P : TaylorSeries m (t.band.val + 1)) (hpoly : TaylorSeries.ScaleProducts F P)
    (hP : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
          (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        ∀ p ∈ P, SubJetBound (fun x => p.2.value (S.valuation x)) ((A.test idx).input z) word
          (D * Real.exp ((((p.2.factors.length : ℝ) * eta) + epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  have hex := fun q : {p // p ∈ P} => scaleProductCoefficient_fringe_subJetBound_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext q.1.2 (hpoly q.1 q.2)
      (hP q.1 q.2) eta epsilon heta heps hside
  choose Hs Ds hDs hHs hbound using hex
  let H : RateThreshold m := ⟨P.attach.flatMap fun q => (Hs q).comparisons⟩
  let D := (P.attach.map Ds).sum
  have hD : 0 ≤ D := List.sum_nonneg fun c hc => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    exact hDs q
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, he⟩ := List.mem_flatMap.mp he
    exact hHs q e he
  · intro idx word hw z hz hb hr terms S hS hxS hDset p hp
    let q : {p // p ∈ P} := ⟨p, hp⟩
    have hq : q ∈ P.attach := List.mem_attach P q
    have hrq : (Hs q).Ready (A.test idx).path z.re := by
      intro e he
      exact hr e (List.mem_flatMap.mpr ⟨q, hq, he⟩)
    have hle : Ds q ≤ D := List.single_le_sum (fun c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      exact hDs v) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact (hbound q idx word hw z hz hb hrq terms S hS hxS hDset).mono
      (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))

end Hilbert16.ExponentialMonomial
