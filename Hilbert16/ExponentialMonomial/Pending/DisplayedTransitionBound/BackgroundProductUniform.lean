import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFactorUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundProductStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BoundedProductApproximation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveProductBoundaries
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual background products at the original nested positive cutoffs -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every original background suffix product approximates the matching
actual product, with numerical bounds and the same reserved source cost.
Finite product length changes constants only. -/
theorem backgroundProduct_uniform_of_source_count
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
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta)
    (pre ls : List (Fin m)) (hsplit : List.finRange m = pre ++ ls) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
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
        let f := backgroundRoomProduct hnext τ s S.room ls
        let g := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.backgroundProduct kids M τ ls)
        SubJetBound f ((A.test idx).input z) word D ∧
        SubJetBound g ((A.test idx).input z) word D ∧
        SubJetBound (fun x => f x - g x) ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  induction ls generalizing pre with
  | nil =>
      refine ⟨⟨[]⟩, 1, le_rfl, ?_, ?_⟩
      · simp
      · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD f g
        have hf : f = fun _ => 1 := by funext x; simp [f, backgroundRoomProduct]
        have hg : g = fun _ => 1 := by
          funext x
          simp [g, BandExpansion.backgroundProduct, TaylorSeries.value_one]
        rw [hf, hg]
        refine ⟨by simpa using subJetBound_const (1 : ℂ) ((A.test idx).input z) word,
          by simpa using subJetBound_const (1 : ℂ) ((A.test idx).input z) word, ?_⟩
        simpa using (subJetBound_const (0 : ℂ) ((A.test idx).input z) word).mono
          (show ‖(0 : ℂ)‖ ≤ 1 * Real.exp _ by simpa using Real.exp_nonneg _)
  | cons l ls ih =>
      have hsplit' : List.finRange m = (pre ++ [l]) ++ ls := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsplit
      obtain ⟨Hs, Ds, hDs, hHs, hsuffix⟩ := ih (pre ++ [l]) hsplit'
      obtain ⟨Hf, Df, hDf, hHf, hfactor⟩ := backgroundFactor_uniform_of_source_count
        C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound
        eta heta hM hdepth hside l epsilon heps hgap
      have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
        have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
        apply mul_nonneg _ heta.le
        linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
      obtain ⟨Hb, Db, hDb, hHb, hboundary⟩ := backgroundProductBoundary_uniform_of_source_count
        C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hbound (hcost.trans_lt hM)
        eta epsilon heta heps hside pre l ls hsplit
      let r := R.derivatives.sup List.length
      let D := productApproxJetConst r Df Ds Db
      let H : RateThreshold m := ⟨(Hf.comparisons ++ Hs.comparisons) ++ Hb.comparisons⟩
      refine ⟨H, D, productApproxJetConst_ge_one _ _ _ _, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hHf e he
          · exact hHs e he
        · exact hHb e he
      · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD f g
        have hrf : Hf.Ready (A.test idx).path z.re := fun e he =>
          hr e (List.mem_append_left _ (List.mem_append_left _ he))
        have hrs : Hs.Ready (A.test idx).path z.re := fun e he =>
          hr e (List.mem_append_left _ (List.mem_append_right _ he))
        have hrb : Hb.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
        let U := s.domain ∩ S.domain
        have hU : IsOpen U := s.domain_open.inter S.domain_open
        have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
        have hrestr : U ⊆ s.domain ∩ S.room.domain :=
          fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩
        have hfs : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x)) U :=
          ((contDiffOn_const.mul (backgroundRoomIncrement_smooth hnext l s S.room)).cexp).mono hrestr
        have hss : ContDiffOn ℝ (⊤ : ℕ∞) (backgroundRoomProduct hnext τ s S.room ls) U :=
          (backgroundRoomProduct_smooth hnext τ s S.room ls).mono hrestr
        have hfa := nonterminalDeepSeries_smooth hnext kids _ _
          (BandExpansion.backgroundFactor_factorsWithin_deep kids M τ l
            (displayedTerms C γ t.sign t.band t.prefixValues)) s S hD
        have hsa := nonterminalDeepSeries_smooth hnext kids _ _
          (BandExpansion.backgroundProduct_factorsWithin_deep kids M τ ls
            (displayedTerms C γ t.sign t.band t.prefixValues)) s S hD
        have hca := nonterminalDeepSeries_smooth hnext kids _ _
          (BandExpansion.backgroundProduct_factorsWithin_deep kids M τ (l :: ls)
            (displayedTerms C γ t.sign t.band t.prefixValues)) s S hD
        have hu : 0 ≤ (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re :=
          fringe_diagonal_real_nonneg idx t.sign t.band hz
        have he1 : Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          nlinarith
        have hstep := subJetBound_product_approximation hU hfs hss hfa hsa hca hxU
          (Finset.le_sup hw) hDf hDs hDb (Real.exp_nonneg _) he1
          (hfactor idx word hw z hz hb hrf s hs hxs terms S hS hxS hD)
          (hsuffix idx word hw z hz hb hrs s hs hxs terms S hS hxS hD)
          (hboundary idx word hw z hz hb hrb s hs hxs terms S hS hxS hD)
        have heq : (fun x => Complex.exp ((τ.background l : ℂ) * backgroundRoomIncrement hnext l s S.room x) *
            backgroundRoomProduct hnext τ s S.room ls x) = f := by
          funext x
          rfl
        rw [heq] at hstep
        exact hstep

end Hilbert16.ExponentialMonomial
