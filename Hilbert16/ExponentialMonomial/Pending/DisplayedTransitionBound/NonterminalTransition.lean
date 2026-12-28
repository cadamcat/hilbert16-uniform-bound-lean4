import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CombinedChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepRemainderJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepTermErrorUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform differentiated remainders of nonterminal transitions -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original finite term estimates give a uniform bound for an actual
nonterminal transition in the common parent and child representatives. -/
theorem displayedNonterminalTransition_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E idx))
          t (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
            t.sign t.band t.prefixValues t.budget).terms word z‖ ≤
          D * Real.exp (-t.budget *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by
  by_cases hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives
  swap
  · refine ⟨⟨[]⟩, 0, le_rfl, ?_, ?_⟩
    · intro e he; simp at he
    · intro idx word hw z hz hb hr
      exact False.elim (hword (R.derivatives_sublist word hw [] (List.nil_sublist word)))
  let parents := displayedTerms C γ t.sign t.band t.prefixValues
  let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
  have hex (q : {τ // τ ∈ parents}) := displayedTermDeepExpansion_error_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG hside t ht hnext hword q.1 q.2
  choose Hs Ds hDs hHs hbound using hex
  let H : RateThreshold m := ⟨parents.attach.flatMap fun q => (Hs q).comparisons⟩
  let D0 := (parents.attach.map Ds).sum
  have hD0 : 0 ≤ D0 := List.sum_nonneg fun c hc => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    exact hDs q
  let D := (parents.length : ℝ) * D0
  refine ⟨H, D, mul_nonneg (Nat.cast_nonneg _) hD0, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, he⟩ := List.mem_flatMap.mp he
    exact hHs q e he
  · intro idx word hw z hz hb hr
    have hwR : word ∈ R.derivatives := hw
    obtain ⟨S0, hx0, hS0, hjets⟩ := exists_displayedParent_commonRoom
      C γ scaleCoeff scaleRep h_src (E idx) t ht hz (B.coverage idx z hb)
    obtain ⟨S, hxS, hS, hsub, hparents, hzero⟩ := exists_displayedTransition_combinedChildRoom
      C γ scaleCoeff scaleRep h_src A E B t ht hnext idx hz hb
    have hDset := deepChildFactorSet_subset_common kids parents _ hparents hzero
    let U := S0.domain ∩ S.domain
    have hU : IsOpen U := S0.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hx0, hxS⟩
    let Err := fun (τ : TaylorTerm m t.band.val) (x : ComplexSpace (n + k)) =>
      τ.value (S0.valuation x) - TaylorSeries.value (S.valuation x) (S0.room.scaleValue t.band x)
        (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ)
    have hEs : ∀ τ ∈ parents, ContDiffOn ℝ (⊤ : ℕ∞) (Err τ) U := fun τ hτ =>
      nonterminalTermDeepExpansion_error_smooth hnext kids parents S0 S hDset τ hτ _
    have hterms : ∀ τ ∈ parents, SubJetBound (Err τ) ((A.test idx).input z) word
        (D0 * Real.exp (-t.budget *
          (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
      intro τ hτ
      let q : {τ // τ ∈ parents} := ⟨τ, hτ⟩
      have hq : q ∈ parents.attach := List.mem_attach parents q
      have hrq : (Hs q).Ready (A.test idx).path z.re := fun e he =>
        hr e (List.mem_flatMap.mpr ⟨q, hq, he⟩)
      have hle : Ds q ≤ D0 := List.single_le_sum (fun c hc => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        exact hDs v) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (hbound q idx word hwR z hz hb hrq S0 hS0 hx0 _ S hS hxS hDset).mono
        (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))
    have hsum := subJetBound_list_sum_const hU hEs hxU
      (mul_nonneg hD0 (Real.exp_nonneg _)) hterms
    rw [displayedTransitionRemainderJet_eq_nonterminal_deep C γ scaleCoeff scaleRep h_src A E B
      t ht hnext idx hz hb S0 hx0 hS0 hjets S hsub hxS hS word]
    exact (hsum.mono (le_of_eq (by dsimp [D]; ring))) word (List.Sublist.refl word)

end Hilbert16.ExponentialMonomial
