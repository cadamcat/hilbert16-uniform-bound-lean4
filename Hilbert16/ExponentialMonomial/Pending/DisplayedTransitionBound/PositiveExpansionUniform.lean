import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundProductStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundProductUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BoundedProductApproximation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveProductBoundaries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateFactorUniform
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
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
/-! # The actual positive multiplier at its original finite cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The complete original positive expansion approximates the actual
multiplier above the paid source loss. All original nested cutoffs share
one raw allowance with the parent factors reserved. -/
theorem positiveExpansion_uniform_of_source_count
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
        let f := fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x)
        let g := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.positiveExpansion F kids M τ)
        SubJetBound f ((A.test idx).input z) word D ∧
        SubJetBound g ((A.test idx).input z) word D ∧
        SubJetBound (fun x => f x - g x) ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨Hb, Db, hDb, hHb, hbackground⟩ := backgroundProduct_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound
    eta heta hM hdepth hside epsilon heps hgap [] (List.finRange m) rfl
  obtain ⟨Hr, Dr, hDr, hHr, hroot⟩ := rootRateFactor_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound
    eta heta hM hdepth hside epsilon heps hgap
  have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
    have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
    apply mul_nonneg _ heta.le
    linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
  obtain ⟨Ht, Dt, hDt, hHt, hboundary⟩ := positiveExpansionBoundary_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hbound (hcost.trans_lt hM)
    eta epsilon heta heps hside
  let r := R.derivatives.sup List.length
  let D := productApproxJetConst r Db Dr Dt
  let H : RateThreshold m := ⟨(Hb.comparisons ++ Hr.comparisons) ++ Ht.comparisons⟩
  refine ⟨H, D, productApproxJetConst_ge_one _ _ _ _, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHb e he
      · exact hHr e he
    · exact hHt e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD f g
    have hrb : Hb.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_left _ he))
    have hrr : Hr.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_right _ he))
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    have hrestr : U ⊆ s.domain ∩ S.room.domain :=
      fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩
    have hbs := (backgroundRoomProduct_smooth hnext τ s S.room (List.finRange m)).mono hrestr
    have hrs := ((positiveRoomExponent_smooth hnext (BandExpansion.rateOnlyTerm τ) s S.room).cexp).mono hrestr
    have hX := BandExpansion.backgroundProduct_factorsWithin_deep kids M τ (List.finRange m)
      (displayedTerms C γ t.sign t.band t.prefixValues)
    have hArg := BandExpansion.rootRateArgument_factorsWithin_deep F kids M τ
      (displayedTerms C γ t.sign t.band t.prefixValues)
    have hY := (TaylorSeries.factorsWithin_exponential _ _ hArg).2.2 M
    have hPos : TaylorSeries.FactorsWithin
        (deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues))
        (BandExpansion.positiveExpansion F kids M τ) :=
      (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _
        ((TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _ hX hY)
    have hba := nonterminalDeepSeries_smooth hnext kids _ _ hX s S hD
    have hra := nonterminalDeepSeries_smooth hnext kids _ _ hY s S hD
    have hpa := nonterminalDeepSeries_smooth hnext kids _ _ hPos s S hD
    have hu : 0 ≤ (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re :=
      fringe_diagonal_real_nonneg idx t.sign t.band hz
    have he1 : Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    have hstep := subJetBound_product_approximation hU hbs hrs hba hra hpa hxU
      (Finset.le_sup hw) hDb hDr hDt (Real.exp_nonneg _) he1
      (hbackground idx word hw z hz hb hrb s hs hxs terms S hS hxS hD)
      (hroot idx word hw z hz hb hrr s hs hxs terms S hS hxS hD)
      (hboundary idx word hw z hz hb hrt s hs hxs terms S hS hxS hD)
    have heq : (fun x => backgroundRoomProduct hnext τ s S.room (List.finRange m) x *
        Complex.exp (positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room x)) = f := by
      funext x
      exact backgroundRoomProduct_mul_root hnext τ s S.room x
    rw [heq] at hstep
    simpa only [backgroundRoomProduct_mul_root] using hstep

end Hilbert16.ExponentialMonomial
