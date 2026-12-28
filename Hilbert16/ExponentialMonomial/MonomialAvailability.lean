import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedNextItems
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FactorGrowthOnBand
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.BackgroundLabelRoomRealization
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.BackgroundRoomRealization
import Hilbert16.ExponentialMonomial.Pending.DisplayedChildrenCommonRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedFactorDemandSourceGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedFiniteSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedLeafRoomJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedNonrootCommonJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedNormalizationJet
import Hilbert16.ExponentialMonomial.Pending.DisplayedRawJoinLoss
import Hilbert16.ExponentialMonomial.Pending.DisplayedRawSourceAssembly
import Hilbert16.ExponentialMonomial.Pending.DisplayedRawSourceInput
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceLossEvent
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTerminalTermJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormLength
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderTermBound
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderWordFormula
import Hilbert16.ExponentialMonomial.Pending.JetBoundAdd
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.ExponentialMonomial.Pending.JetBoundConstMul
import Hilbert16.ExponentialMonomial.Pending.JetBoundExp
import Hilbert16.ExponentialMonomial.Pending.JetBoundMul
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialRemainder
import Hilbert16.ExponentialMonomial.Pending.TaylorPrefixExpansionRegroup
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.ScaleJetSystemData
/-!
# Output bounds of the displayed monomial from the base bounds
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section RawInputLeaves

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  (ι : Type) (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))
  (B_base : DifferentiatedPacketBounds A_base E_base)
  (K : ℝ)


/-- Growth of the displayed labels of every growth extension `L` from growth of
the base labels of its source request: the Taylor terms of each label are
bounded through their base factors, backgrounds and later scales.
Source: 04-calculus.tex:101–109,288–306. -/
theorem displayedLabelGrowth_ofBase (L : PacketRequest m n k b) (hL : L.GrowthExtension R)
    (hG : PacketLabelGrowth A_base E_base (displayedSourceRequest F C γ scaleCoeff scaleRep L) K) :
    PacketLabelGrowth
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) L
      (displayedGrowthTransport F C γ scaleCoeff L K) := by
  exact displayedLabelGrowth_of_reads F C γ scaleCoeff scaleRep h_src ι A_base E_base K L
    (displayedFactorDemand_growthExtension_source F C γ scaleCoeff scaleRep L).refines.growthDemand hG

end RawInputLeaves

theorem rateThreshold_ready_append_left {P : FreePath F} {u : ℝ} {H₁ H₂ : RateThreshold m}
    (h : (⟨H₁.comparisons ++ H₂.comparisons⟩ : RateThreshold m).Ready P u) : H₁.Ready P u :=
  fun e he => h e (List.mem_append_left _ he)

theorem rateThreshold_ready_append_right {P : FreePath F} {u : ℝ} {H₁ H₂ : RateThreshold m}
    (h : (⟨H₁.comparisons ++ H₂.comparisons⟩ : RateThreshold m).Ready P u) : H₂.Ready P u :=
  fun e he => h e (List.mem_append_right _ he)

/-- Existence of the raw-side input bundle for `displayedDifferentiatedBoundsOfBase`,
assembled from the three leaves above by merging their thresholds and constants.
Source: 04-calculus.tex:288–354,407–452. -/
theorem displayedBaseRawInput_exists (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type)
    (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    Nonempty (DisplayedBaseRawInput F C γ scaleCoeff scaleRep
      h_src ι A_base E_base B_base) := by
  obtain ⟨H₁, K₁, hH₁, hgrowth⟩ :=
    displayedRawGrowth_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K hG
  obtain ⟨H₂, K₂, hH₂, htrans⟩ :=
    displayedTransitionBound_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K hG hside
  obtain ⟨κ, κ', hL, hLJ⟩ := displayedRawLoss_join_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
  obtain ⟨S⟩ := displayedRawSourceInput_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
    K hL hLJ hG hside
  let H : RateThreshold m := ⟨H₁.comparisons ++ (H₂.comparisons ++ S.threshold.comparisons)⟩
  have h1 : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → H₁.Ready P u :=
    fun h => rateThreshold_ready_append_left h
  have h2 : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → H₂.Ready P u :=
    fun h => rateThreshold_ready_append_left (rateThreshold_ready_append_right h)
  have h3 : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → S.threshold.Ready P u :=
    fun h => rateThreshold_ready_append_right (rateThreshold_ready_append_right h)
  refine ⟨{
    rawThreshold := H
    rawThreshold_expressions := fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hH₁ e he
      · rcases List.mem_append.mp he with he | he
        · exact hH₂ e he
        · exact S.threshold_expressions e he
    C_raw := max K₁ S.prefactor
    raw_growth := fun i sign j α word hw z hz main hb hr =>
      (hgrowth.room i sign j α word hw z hz main hb (h1 hr)).trans
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
          ((A_base.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)).le)
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).path.enteringExceptional_nonnegative j)))
    raw_side_growth := fun i sign j α word hw z hz main hb hr =>
      (hgrowth.side i sign j α word hw z hz main hb (h1 hr)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le)
    raw_column_growth := fun i u hcol =>
      ⟨fun sign j α word hw z hz hzu main hb hr =>
        ((hgrowth.column i u hcol).1 sign j α word hw z hz hzu main hb (h1 hr)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)).le),
       fun sign j hj α hineq word hw z hzc hzd main hb hr hwin =>
        ((hgrowth.column i u hcol).2 sign j hj α hineq word hw z hzc hzd main hb (h1 hr) hwin).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((A_base.test i).geometry.scale_re_positive le_rfl hzd).le)⟩
    C_tr := K₂
    transition_bound := fun t ht i word hw z hz hb hr =>
      htrans t ht i word hw z hz hb (h2 hr)
    rawSources := fun i sign j s α ha word hw direction =>
      strengthenDecomposition (fun _ hr => h3 hr) (S.rawSources i sign j s α ha word hw direction)
    rawSourceCount := S.sourceCount
    rawSource_count := S.source_count
    rawSourcePrecision := S.precision
    rawSourcePrecision_positive := S.precision_positive
    rawSource_precision := S.source_precision
    rawSource_cost_lower := S.source_cost_lower
    rawSource_prefactor := fun i sign j s α ha word hw direction q =>
      (S.source_prefactor i sign j s α ha word hw direction q).trans (le_max_right _ _)
    lossFactor := κ
    lossShift := κ'
    raw_loss := hL
    raw_join_loss := hLJ
    joinReserve := S.joinReserve
    joinReserve_base := S.joinReserve_base
    joinReserve_lt_one := S.joinReserve_lt_one
    rawSource_losses := fun eta c heta hc cut hB i sign j s α ha word hw direction q =>
      DisplayedTermLosses.strengthen F C γ scaleCoeff scaleRep h_src A_base E_base
        (fun _ hr => h3 hr) (S.source_losses eta c heta hc cut hB i sign j s α ha word hw direction q)
    rawSource_base := fun i sign j s α ha word hw direction q hn => by
      obtain ⟨s_b, h1, h2, h3', h4, h5⟩ := S.source_base i sign j s α ha word hw direction q hn
      exact ⟨s_b, h1, h2, h3', h4, fun z hz hr hv => h5 z hz (h3 hr) hv⟩
    rawSource_join_base := fun i sign j s α ha word hw direction q j' hn => by
      obtain ⟨s_b, h1, h2, h3', h4, h5, h6⟩ :=
        S.source_join_base i sign j s α ha word hw direction q j' hn
      exact ⟨s_b, h1, h2, h3', h4, h5, fun z hz hr hv => h6 z hz (h3 hr) hv⟩ }⟩

/-- Base safe columns are safe columns of the assembled displayed bounds. -/
theorem displayedDifferentiatedBoundsOfBase_column (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base)
    (i : ι) (u : ℝ) (hcol_base : SafeColumn (E_base i) B_base.threshold B_base.constant u) :
    SafeColumn (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      (displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
        N_buf H).threshold
      (displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
        N_buf H).constant u :=
  displayedSafeColumnOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H i u hcol_base

/-- The assembled displayed bounds keep the base safe columns, are
loss-controlled wherever the base is, every displayed cutoff source lies in a
base cutoff source with the same cost, and every displayed join source lies in
a base join source and keeps its reserved join precision.
Source: 04-calculus.tex:305–310,407–452. -/
theorem displayedDifferentiatedBoundsOfBase_output (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base) :
    PreparedBoundsOutput B_base
      (displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
        N_buf H) where
  safe_columns := displayedDifferentiatedBoundsOfBase_column F C γ scaleCoeff scaleRep h_src ι
    A_base E_base B_base N_buf H
  loss_transport := by
    refine ⟨H.lossFactor, H.lossShift, H.raw_loss.factor_nonneg, H.raw_loss.shift_nonneg, ?_, ?_⟩
    · intro eta c heta hc i sign j z U hz hB
      have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
      have hX : 0 ≤ eta * U + c :=
        le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) (hB.2 sign j j le_rfl hz)
      have hκ1 := H.raw_loss.factor_ge_one
      have hκ' := H.raw_loss.shift_nonneg
      have hmono : ∀ t, t ≤ eta * U + c →
          t ≤ H.lossFactor * eta * U +
            (H.lossFactor * c + H.lossShift) := by
        intro t ht
        have : eta * U + c ≤
            H.lossFactor * (eta * U + c) + H.lossShift := by
          nlinarith
        linarith
      have hraw := H.raw_loss.raw_loss eta c heta hc i sign j z U hz hB
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hB
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro sign' α hα word hw hd
        have := hraw sign' α
          (PacketTest.mainLossDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) hα)
          word hw hd
        linarith
      · rintro sign' j' α l ⟨u, hu, hs, hbn, hlab⟩ word hw demand hd
        obtain ⟨v, hv, hs', hb', hl', ho', hvz⟩ := demand
        exact hmono _ (h2 sign' j' α l ⟨u, hWQ.2.2.2.1 u hu, hs, hbn, hlab⟩ word (hWQ.2.2.1 hw)
          ⟨v, hWQ.2.2.2.1 v hv, hs', hb', hl', ho',
            (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hvz⟩ hd)
      · intro l word hw
        exact hmono _ (h3 l word (hWQ.2.2.1 hw))
      · intro r hr hb word hw
        change logPlusNorm ((displayedNormalization F C γ scaleCoeff scaleRep R ι
          (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
          (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
          i sign r hr).jet word z) ≤ _
        have hzr : z ∈ ((A_base.test i).geometry.room sign r.band).domain := hb ▸ hz
        rw [displayedNormalization_jet_eq_base F C γ scaleCoeff scaleRep h_src A_base E_base
          i sign r hr (B_base.normalization i sign r hr) word hzr]
        exact hmono _ (h4 r hr hb word (hWQ.2.2.1 hw))
      · intro sign' j' l hjl hd
        exact hmono _ (h5 sign' j' l hjl ((A_base.test i).weaken_domain_subset hWQ hd))
    · exact H.raw_join_loss.join_loss
  sources := by
    rintro ⟨i, sign, j, a, ha, word, hw, direction, q⟩ hn
    have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
    cases a with
    | raw s α =>
      obtain ⟨s_b, h1, h2, h3, h4, h5⟩ := H.rawSource_base i sign j s α ha word hw direction q hn
      refine ⟨s_b, h1, h2, h3, h4, fun z hz => ?_, fun z hz => ?_⟩
      · exact (h5 z ((A_base.test i).weaken_domain_subset hWQ hz.1.1.1.1)
          (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hz.1.1.2.2)
          hz.2).1
      · exact (h5 z ((A_base.test i).weaken_domain_subset hWQ hz.1.1.1.1)
          (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hz.1.1.2.2)
          hz.2).2
    | background s j' l =>
      refine ⟨⟨i, sign, j, _, displayedRequested_background F C γ scaleCoeff scaleRep ha, word,
        hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, fun z _ => rfl⟩
      · have := hn
        simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
          displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        trivial
    | backgroundRaw l s α =>
      refine ⟨⟨i, sign, j, _, displayedRequested_backgroundRaw F C γ scaleCoeff scaleRep h_src ha,
        word, hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, fun z _ => rfl⟩
      · have := hn
        simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
          displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        obtain ⟨v, hv, hs, hb, he, ho, hz'⟩ := hz.1.2
        exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
          (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz'⟩
    | logarithm _ _ _ => exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
    | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim
  joins := by
    rintro ⟨i, sign, j, a, ha, word, hw, direction, q⟩ j₀ hn
    have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
    cases a with
    | raw s α =>
      obtain ⟨s_b, h1, h2, h3, h4, h5, h6⟩ :=
        H.rawSource_join_base i sign j s α ha word hw direction q j₀ hn
      exact ⟨s_b, h1, h2, h3, h4, fun z hz =>
        h6 z ((A_base.test i).weaken_domain_subset hWQ hz.1.1.1.1) (displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hz.1.1.2.2) hz.2,
        h5⟩
    | background s j' l =>
      refine ⟨⟨i, sign, j, _, displayedRequested_background F C γ scaleCoeff scaleRep ha, word,
        hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, ?_⟩
      · have := hn
        simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
          displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        trivial
      · exact mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos (PacketSource.precision_positive _) (PacketSource.costLower_positive _)).le
    | backgroundRaw l s α =>
      refine ⟨⟨i, sign, j, _, displayedRequested_backgroundRaw F C γ scaleCoeff scaleRep h_src ha,
        word, hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, ?_⟩
      · have := hn
        simpa [PacketSourceIndex.term, displayedDifferentiatedBoundsOfBase, displayedOutputSources,
          displayedDecompositionOfBase, displayedSourceOfBase, displayedMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        obtain ⟨v, hv, hs, hb, he, ho, hz'⟩ := hz.1.2
        exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
          (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz'⟩
      · exact mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos (PacketSource.precision_positive _) (PacketSource.costLower_positive _)).le
    | logarithm _ _ _ => exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
    | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim

/-- Existence of differentiated bounds for a base-evaluated controlled test
family of the displayed monomial core.
Source: 04-calculus.tex:325–354. -/
theorem displayedDifferentiatedBounds_exists (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type)
    (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)),
      PreparedBoundsOutput B_base B' := by
  obtain ⟨H⟩ := displayedBaseRawInput_exists C γ scaleCoeff scaleRep
    h_src ι A_base E_base B_base K hG hside
  exact ⟨displayedDifferentiatedBoundsOfBase F C γ scaleCoeff scaleRep
    h_src ι A_base E_base B_base 0 H,
    displayedDifferentiatedBoundsOfBase_output F C γ scaleCoeff scaleRep h_src ι A_base E_base
      B_base 0 H⟩

/-- Independent tests for the displayed monomial plan.
Source: 04-calculus.tex:704–794. -/
theorem monomialIndependentTests (C : PacketCore Tag F n b) (D : PacketData C)
    (_V : PacketPathSupply C D) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b)
    (targets : PacketTargets (displayedCore F C γ scaleCoeff scaleRep)
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working) :
    Nonempty (IndependentAnchorTests targets
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).comparisons) := by
  obtain ⟨I_C⟩ := D.independent_tests
    (displayedBaseRequest F C γ scaleCoeff scaleRep D R)
    (displayedBaseTargets F C D γ scaleCoeff scaleRep R targets)
  exact ⟨displayedIndependentAnchorTestsOfBase F C D γ scaleCoeff scaleRep R targets I_C⟩

/-- Unit-indexed test family wrapping one member of an indexed family. -/
def displayedUnitFamily {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (q : ι) :
    ControlledPacketTests F b R Unit where
  test := fun _ => A.test q
  ordinary_forward_strip := fun _ => A.ordinary_forward_strip q
  ordinary_room_width := fun _ => A.ordinary_room_width q
  anchorFloor := A.anchorFloor
  anchor_floor := fun _ => A.anchor_floor q
  startFloor := A.startFloor
  start_floor := fun _ => A.start_floor q
  polylogBound := A.polylogBound
  polylog_bound := fun _ => A.polylog_bound q
  bufferBound := A.bufferBound
  buffer_bound := fun _ => A.buffer_bound q
  free_rules := fun _ => A.free_rules q
  cap_control := A.cap_control.reindex (fun _ => q) (fun _ => rfl) (fun _ => le_rfl)
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := fun _ => A.comparisons_diverge q
  ordinary_jet_bound := fun _ => A.ordinary_jet_bound q
  positive_jet_small := fun L _ => A.positive_jet_small L q
  backgroundControl := fun _ => A.backgroundControl q
  background_domain := fun _ => A.background_domain q
  background_value := fun _ => A.background_value q
  background_reference := fun _ => A.background_reference q
  background_bound := fun _ => A.background_bound q
  geometry_bound := fun _ => A.geometry_bound q
  geometry_error := A.geometry_error
  geometry_error_bound := fun _ => A.geometry_error_bound q
  individual_return := fun W hW hWb _ => A.individual_return W hW hWb q
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict (fun _ => q)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Set.Subset.rfl) le_rfl
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun _ => hK q⟩
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun _ => hC q⟩

/-- Selected history state for the displayed monomial plan: a base history
refining the source request, together with the growth of the source labels on
the base state at the base growth bound and the side weight absorbing it.
Source: 04-calculus.tex:288–310. -/
structure DisplayedHistory (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) where
  request : PacketRequest m n k b
  baseHistory : D.availability.History
  source_refines :
    (displayedSourceRequest F C γ scaleCoeff scaleRep request).Refines
      (D.availability.state baseHistory).request
  joins_eq :
    (D.availability.state baseHistory).request.retainedJoins = request.retainedJoins
  growth : PacketLabelGrowth (D.availability.state baseHistory).family
    (D.availability.state baseHistory).evaluation
    (displayedSourceRequest F C γ scaleCoeff scaleRep request)
    (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep request))
  side : displayedSideNeed F C γ scaleCoeff request
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep request)) ≤
    (D.availability.state baseHistory).request.minimumSideWeight

namespace DisplayedHistory

variable {C : PacketCore Tag F n b} {D : PacketData C} {γ : Space m}
  {scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b}
  {scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)}

def workingRequest (h : DisplayedHistory C D γ scaleCoeff scaleRep) :
    PacketRequest m n k b :=
  displayedMergeRequest F C γ scaleCoeff scaleRep
    h.request (D.availability.state h.baseHistory).request

def family (h : DisplayedHistory C D γ scaleCoeff scaleRep) :
    ControlledPacketTests F b h.workingRequest Unit :=
  (D.availability.state h.baseHistory).family.weaken
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
      h.request (D.availability.state h.baseHistory).request h.source_refines)
    rfl

def evaluation (h : DisplayedHistory C D γ scaleCoeff scaleRep) :
    ∀ u, PacketEvaluation (displayedCore F C γ scaleCoeff scaleRep)
      (h.family.test u) :=
  fun u => displayedEvaluationOfBase F C γ scaleCoeff scaleRep
    h.source_refines ((D.availability.state h.baseHistory).evaluation u)

private theorem room (h : DisplayedHistory C D γ scaleCoeff scaleRep) (sign : Bool) (j : Fin m) :
    (h.family.test ()).geometry.room sign j =
      ((D.availability.state h.baseHistory).family.test ()).geometry.room sign j :=
  ((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
      h.request (D.availability.state h.baseHistory).request h.source_refines) rfl sign j

end DisplayedHistory

/-- Path state assembled from a displayed history: its bounds come from the
base state bounds, the base growth of the source labels and the side weight.
Source: 04-calculus.tex:300–310. -/
def displayedHistoryState (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (h : DisplayedHistory C D γ scaleCoeff scaleRep) :
    PacketPathState (displayedCore F C γ scaleCoeff scaleRep) :=
  { request := h.workingRequest
    family := h.family
    evaluation := h.evaluation
    bounds := (displayedDifferentiatedBounds_exists C γ scaleCoeff scaleRep
      h.source_refines Unit (D.availability.state h.baseHistory).family
      (D.availability.state h.baseHistory).evaluation (D.availability.state h.baseHistory).bounds
      _ h.growth h.side).choose }

private theorem displayedNextBaseRequest_refines_right
    (Q R'_src : PacketRequest m n k b) :
    R'_src.Refines (displayedNextBaseRequest Q R'_src) :=
  ⟨Finset.subset_union_right, Set.Subset.rfl, Finset.subset_union_right,
    fun _ hu => List.mem_append_right _ hu, le_rfl, fun _ => le_rfl,
    fun _ ht => List.mem_append_right _ ht, Set.Subset.rfl,
    le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ hU => List.mem_append_right _ hU⟩

/-- The base request handed to `V.next`: the joined request with the side
weight absorbing the outer losses of the later displayed request. -/
def displayedNextRequest (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q R' : PacketRequest m n k b) : PacketRequest m n k b :=
  (displayedNextBaseRequest Q (displayedSourceRequest F C γ scaleCoeff scaleRep R')).raiseSideWeight
    (displayedSideNeed F C γ scaleCoeff R'
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R')))

theorem displayedSource_growthExtension_next (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (Q R' : PacketRequest m n k b) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep R').GrowthExtension
      (displayedNextRequest C D γ scaleCoeff scaleRep Q R') :=
  ⟨(displayedNextBaseRequest_refines_right Q _).trans
      (PacketRequest.growthExtension_raiseSideWeight _ _).refines,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A displayed continuation at a held join only reads native words
already present on its original path. -/
theorem displayedNextRequest_wordsKept_of_refines {C : PacketCore Tag F n b}
    {D : PacketData C} {γ : Space m}
    {scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b}
    {scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)}
    {Q R R' : PacketRequest m n k b}
    (refines : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (words : WordsKept (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) R') :
    WordsKept Q (displayedNextRequest C D γ scaleCoeff scaleRep Q R') := by
  intro held
  change Q.derivatives ∪ (displayedSourceRequest F C γ scaleCoeff scaleRep R').derivatives ⊆ Q.derivatives
  refine Finset.union_subset Finset.Subset.rfl ?_
  rw [(displayedSourceRequest_controlsSame F C γ scaleCoeff scaleRep R').derivatives]
  exact (words held).trans refines.2.2.1

theorem displayedNextRequest_wordsKept {C : PacketCore Tag F n b} {D : PacketData C} {γ : Space m}
    {scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b}
    {scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)}
    (h : DisplayedHistory C D γ scaleCoeff scaleRep) {R' : PacketRequest m n k b}
    (words : WordsKept h.workingRequest R') :
    WordsKept (D.availability.state h.baseHistory).request
      (displayedNextRequest C D γ scaleCoeff scaleRep (D.availability.state h.baseHistory).request R') :=
  displayedNextRequest_wordsKept_of_refines h.source_refines words

/-- At the actual next native request, the old source pays the output
extension's held demands. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:291–313. -/
theorem displayedNextRequest_held {C : PacketCore Tag F n b} {D : PacketData C} {γ : Space m}
    {scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b}
    {scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)}
    (h : DisplayedHistory C D γ scaleCoeff scaleRep) {R' : PacketRequest m n k b}
    (kept : HeldDemandsKept h.workingRequest R') :
    HeldDemandsKept (D.availability.state h.baseHistory).request
      (displayedNextRequest C D γ scaleCoeff scaleRep (D.availability.state h.baseHistory).request R') :=
  displayedNextBaseRequest_held
    (displayedSourceRequest_heldInNative C γ scaleCoeff scaleRep h.source_refines kept) _

theorem displayedNextRequest_laterExtension
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (h : DisplayedHistory C D γ scaleCoeff scaleRep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R') :
    LaterRequestExtension (D.availability.state h.baseHistory).request
      (displayedNextRequest C D γ scaleCoeff scaleRep
        (D.availability.state h.baseHistory).request R') := by
  have hR'_src := displayedSourceRequest_refines F C γ scaleCoeff scaleRep R'
  rcases hr with ⟨href, heps, hbuf, hsafe, hcol, hnorm, old⟩
  rcases href with ⟨_, hj, hd, _, hw, he, _, hn, hjet, hTaylor, hb, hs, hg, _⟩
  rcases hR'_src with ⟨_, _, _, _, _, _, _, _, _, _, _, hs', hg', _⟩
  refine ⟨⟨Finset.subset_union_left, hj, Finset.subset_union_left,
    fun _ hu => List.mem_append_left _ hu, hw.trans (le_max_left _ _), he,
    fun _ ht => List.mem_append_left _ ht, hn, hjet, hTaylor, hb,
    hs'.trans hs, hg'.trans hg, fun _ hU => List.mem_append_left _ hU⟩, heps, hbuf, hsafe, hcol,
    hnorm, by
      intro t ht hj
      rcases List.mem_append.mp ht with known | entry
      · exact known
      apply h.source_refines.2.2.2.2.2.2.1
      rcases List.mem_append.mp entry with prior | factors
      · apply List.mem_append_left
        rcases List.mem_append.mp prior with plain | deeper
        · exact List.mem_append_left _ (old t plain hj)
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp deeper
        exact List.mem_append_right _ (List.mem_map.mpr ⟨u, old u hu hj, rfl⟩)
      · obtain ⟨u, hu, generated⟩ := List.mem_flatMap.mp factors
        have same : t.band = u.band := by
          unfold displayedFactorTransitions at generated
          rcases List.mem_cons.mp generated with rfl | mapped
          · rfl
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp mapped
          rfl
        rw [same] at hj
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨u, old u hu hj, generated⟩)⟩

/-- One-step later-request extension of a displayed history along the same
path, at the raised joined base request. -/
def displayedHistoryNext (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (h : DisplayedHistory C D γ scaleCoeff scaleRep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept h.workingRequest R') :
    DisplayedHistory C D γ scaleCoeff scaleRep :=
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  let R'_next := displayedNextRequest C D γ scaleCoeff scaleRep Q R'
  let hr_base := displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep h R' hr
  let nativeHeld := displayedNextRequest_held h words
  let b' := V.next h.baseHistory R'_next hr_base nativeHeld
  { request := R'
    baseHistory := b'
    source_refines :=
      (displayedSource_growthExtension_next C D γ scaleCoeff scaleRep Q R').refines.trans
        (V.requested h.baseHistory R'_next hr_base nativeHeld)
    joins_eq := V.extension_joins h.baseHistory R'_next hr_base nativeHeld
    growth := D.uniform_forward_anchors.next_growth h.baseHistory R'_next hr_base nativeHeld _
      (displayedSource_growthExtension_next C D γ scaleCoeff scaleRep Q R')
    side := (le_max_right _ _).trans (V.requested h.baseHistory R'_next hr_base nativeHeld).2.2.2.2.1 }

/-- The properties of one step demanded by the availability.
Source: 04-calculus.tex:300–310. -/
theorem displayedHistoryNext_spec (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (h : DisplayedHistory C D γ scaleCoeff scaleRep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept h.workingRequest R') :
    let next := displayedHistoryNext C D γ scaleCoeff scaleRep h R' hr words
    R'.Refines next.workingRequest ∧
      LaterRequestExtension h.workingRequest next.workingRequest ∧
      next.workingRequest.retainedJoins = R'.retainedJoins ∧
      SamePacketPath (h.family.test ()) (next.family.test ()) ∧
      (h.family.test ()).workingAnchor ≤ (next.family.test ()).workingAnchor ∧
      (next.evaluation ()).lift = (h.evaluation ()).lift ∧
      ∀ sign j, j ∈ h.workingRequest.retainedJoins →
        (next.family.test ()).geometry.epsilon j = (h.family.test ()).geometry.epsilon j ∧
        ∀ u, (((next.family.test ()).geometry.room sign j).start < u →
          (((h.family.test ()).geometry.room sign j).start < u →
            (((next.family.test ()).geometry.room sign j).good u =
              ((h.family.test ()).geometry.room sign j).good u))) := by
  intro next
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  let R'_next := displayedNextRequest C D γ scaleCoeff scaleRep Q R'
  have hr_base := displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep h R' hr
  have nativeHeld := displayedNextRequest_held h words
  refine ⟨displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep
      R' (V.state next.baseHistory).request next.source_refines,
    ?_, next.joins_eq,
    V.same_path h.baseHistory R'_next hr_base nativeHeld,
    V.anchor h.baseHistory R'_next hr_base nativeHeld,
    V.lifts h.baseHistory R'_next hr_base nativeHeld,
    fun sign j hj => by
      rw [h.room, next.room]
      exact V.joins h.baseHistory R'_next hr_base nativeHeld sign j hj⟩
  have hcomp_b' := V.compatible h.baseHistory R'_next hr_base nativeHeld
  have hR'_src := displayedSourceRequest_refines F C γ scaleCoeff scaleRep R'
  have hOutputDerivatives := hr.1.2.2.1.trans hR'_src.2.2.1
  have kept := hr.2.2.2.2.2.2
  rcases hr.1 with ⟨hl1, _, _, hu1, _, _, ht1, _, _, _, _, _, _⟩
  rcases hR'_src with ⟨_, _, _, hu2, _, _, _, _, _, _, _, _, _⟩
  rcases hcomp_b' with ⟨⟨_, hj, hd, _, hw, he, _, hn, hjet, hTaylor, hb, hs, hg⟩,
    heps, hbuf, hsafe, hcol, hnorm, _⟩
  have outputLabels : R'.labels ⊆ displayedOutputLabels F C γ scaleCoeff R' :=
    Finset.subset_union_left.trans Finset.subset_union_left
  exact ⟨⟨hl1.trans outputLabels, hj, hOutputDerivatives, fun u hu => hu2 _ (hu1 u hu),
    hw, he, ht1, hn, hjet, hTaylor, hb, hs, hg⟩,
    heps, hbuf, hsafe, hcol, hnorm, kept⟩

theorem packetTest_weaken_heq {O₁ O₂ R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b O₁} {T₂ : PacketTest F n b O₂}
    (hO : O₁ = O₂) (hR : R₁ = R₂) (hT : HEq T₁ T₂)
    (href₁ : R₁.Refines O₁) (href₂ : R₂.Refines O₂) :
    HEq (T₁.weaken href₁) (T₂.weaken href₂) := by
  subst hO hR
  rcases eq_of_heq hT with rfl
  rfl

/-- Displayed histories of the produced base anchor families at the raised base
request, with their properties.
Source: 04-calculus.tex:288–310,704–794. -/
theorem displayedProducedHistories (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b)
    (T : PacketTargets (displayedCore F C γ scaleCoeff scaleRep)
      ((displayedPlan F C γ scaleCoeff scaleRep D) R).working)
    (p : ℕ) (M : Fin p → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I_C : IndependentAnchorTests (displayedBaseTargets F C D γ scaleCoeff scaleRep R T)
        (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).comparisons)
      (history : ℕ → DisplayedHistory C D γ scaleCoeff scaleRep),
      Nonempty (OrdinaryAnchorProfileData I_C) ∧
      (∀ q z, OrdinaryConstraint b M ((I_C.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I_C.family I_C.evaluation) ∧
      Nonempty (UniformAnchorGeometry I_C) ∧ I_C.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I_C.family.test q).geometry.commonStart < u →
        (I_C.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I_C.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b,
        L.GrowthExtension (displayedBaseRequest F C γ scaleCoeff scaleRep D R) →
        PacketLabelGrowth I_C.family I_C.evaluation L (D.uniform_forward_anchors.growthBound L)) ∧
      ∀ q, (history q).request = R ∧
        (D.availability.state (history q).baseHistory).request =
          (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working ∧
        HEq ((D.availability.state (history q).baseHistory).family.test ()) (I_C.family.test q) ∧
        ((D.availability.state (history q).baseHistory).evaluation ()).lift =
          (I_C.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b,
          L.GrowthExtension (displayedBaseRequest F C γ scaleCoeff scaleRep D R) →
          PacketLabelGrowth (D.availability.state (history q).baseHistory).family
            (D.availability.state (history q).baseHistory).evaluation L
            (D.uniform_forward_anchors.growthBound L) := by
  let R_src := displayedBaseRequest F C γ scaleCoeff scaleRep D R
  have hext := displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R
  obtain ⟨I_C, hProfile, hsub, hB, hG, hU, hrate, hgrowth, history_C, hh⟩ :=
    D.uniform_forward_anchors.subspace_produce p M R_src
      (displayedBaseTargets F C D γ scaleCoeff scaleRep R T) hT
  have hside : ∀ q, displayedSideNeed F C γ scaleCoeff R
      (D.uniform_forward_anchors.growthBound (displayedSourceRequest F C γ scaleCoeff scaleRep R)) ≤
        (D.availability.state (history_C q)).request.minimumSideWeight := by
    intro q
    rw [(hh q).1]
    exact (displayedSideNeed_le_base F C γ scaleCoeff scaleRep D R).trans
      (D.plan R_src).refines.2.2.2.2.1
  let history : ℕ → DisplayedHistory C D γ scaleCoeff scaleRep := fun q =>
    { request := R
      baseHistory := history_C q
      source_refines := by
        rw [(hh q).1]
        exact hext.refines.trans (D.plan R_src).refines
      joins_eq := by
        rw [(hh q).1]
        exact D.availability.initial_joins R_src
      growth := (hh q).2.2.2 _ hext
      side := hside q }
  exact ⟨I_C, history, hProfile, hsub, hB, hG, hU, hrate, hgrowth, fun q => ⟨rfl, (hh q).1, (hh q).2.1,
    (hh q).2.2.1, (hh q).2.2.2⟩⟩

/-- Path availability for the displayed monomial plan.
Source: 04-calculus.tex:300–310. -/
def monomialAvailability (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketAvailability (displayedCore F C γ scaleCoeff scaleRep)
      (displayedPlan F C γ scaleCoeff scaleRep D) where
  History := DisplayedHistory C D γ scaleCoeff scaleRep
  state := displayedHistoryState C D γ scaleCoeff scaleRep
  free_rules h := D.availability.free_rules h.baseHistory
  next := displayedHistoryNext C D γ scaleCoeff scaleRep
  requested := fun h R' hr words => (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).1
  compatible := fun h R' hr words => (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).2.1
  initial_joins := displayedPlan_joins F C γ scaleCoeff scaleRep D
  extension_joins := fun h R' hr words =>
    (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).2.2.1
  clock_expression := fun h =>
    h.family.logarithm_comparisons ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
  gap_expressions := fun h j l hjl => h.family.gap_comparisons j l hjl
  same_path := fun h R' hr words => (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).2.2.2.1
  anchor := fun h R' hr words => (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).2.2.2.2.1
  lifts := fun h R' hr words => (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).2.2.2.2.2.1
  joins := fun h R' hr words sign j hj =>
    (displayedHistoryNext_spec C D γ scaleCoeff scaleRep h R' hr words).2.2.2.2.2.2 sign j hj
  join_collars := fun h R' hr words sign j hj => by
    change j.val + 1 < m → ∀ z ∈ (((displayedHistoryNext C D γ scaleCoeff scaleRep h R' hr words).family.test
      ()).geometry.room sign j).collar, ((h.family.test ()).geometry.room sign j).start < z.re →
        z ∈ ((h.family.test ()).geometry.room sign j).collar
    rw [h.room, DisplayedHistory.room]
    exact D.availability.join_collars h.baseHistory _
      (displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep h R' hr)
        (displayedNextRequest_held h words) sign j hj
  collar_window := fun h R' hr words =>
    (displayedSourceRequest_controlsSame F C γ scaleCoeff scaleRep R').collarWindowConstant.symm.le.trans
      (D.availability.collar_window h.baseHistory _
        (displayedNextRequest_laterExtension C D γ scaleCoeff scaleRep h R' hr)
        (displayedNextRequest_held h words))
  through_anchors := by
    intro R T
    obtain ⟨I_C, history, -, -, -, -, -, -, -, hh⟩ :=
      displayedProducedHistories C D γ scaleCoeff scaleRep R T 0 Fin.elim0
        (fun _ e => e.elim0)
    let I := displayedIndependentAnchorTestsOfBase F C D γ scaleCoeff scaleRep R T I_C
    refine ⟨I, history, fun q => ⟨?_, ?_, (hh q).2.2.2.1⟩⟩
    · change displayedMergeRequest F C γ scaleCoeff scaleRep (history q).request
        (D.availability.state (history q).baseHistory).request = _
      rw [(hh q).1, (hh q).2.1]
      rfl
    · exact packetTest_weaken_heq (hh q).2.1
        (by
          change displayedMergeRequest F C γ scaleCoeff scaleRep (history q).request
            (D.availability.state (history q).baseHistory).request = _
          rw [(hh q).1, (hh q).2.1]
          rfl)
        (hh q).2.2.1
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
          (history q).request (D.availability.state (history q).baseHistory).request
          (history q).source_refines)
        (displayedPlan_refines_base F C γ scaleCoeff scaleRep D R)

end Hilbert16.ExponentialMonomial
