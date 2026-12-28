import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedGrowthNumerical
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedRawJoinLoss
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.NumericalLosses
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceConstants
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Raw bounds retaining their chosen common precision

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Retain the chosen common precision alongside the same source origins. -/
structure DisplayedBaseRawInputWithConstants
    (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    extends DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep h_src ι A E B where
  raw_precision_eq : rawSourcePrecision = (B.joinReserve + 1) / 2 * B.sourcePrecision
  rawThreshold_ready : NumericalSourceLossesOn E B →
    DisplayedNumericalTransitions F C gamma scaleCoeff scaleRep h_src ι A E B →
    PaidByNumericalTail A B.threshold rawThreshold

/-- Construct the raw input and exact source identities in one selection,
then retain them when growth and transition thresholds are combined.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
theorem displayedBaseRawInput_with_constants (C : PacketCore Tag F n b) (γ : Space m)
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
    Nonempty (DisplayedBaseRawInputWithConstants C γ scaleCoeff scaleRep
      h_src ι A_base E_base B_base) := by
  let H₁ := displayedGrowthThreshold A_base
  obtain ⟨K₁, hgrowth⟩ :=
    displayedRawGrowth_at_threshold F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
  have hH₁ := displayedGrowthThreshold_expressions A_base
  have transition : ∃ (H : RateThreshold m) (D : ℝ),
      (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      DisplayedTransitionEstimate F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base H D ∧
      (DisplayedNumericalTransitions F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base →
        PaidByNumericalTail A_base B_base.threshold H) := by
    by_cases numeric : DisplayedNumericalTransitions F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
    · obtain ⟨tail, D, names, estimates⟩ := numeric
      refine ⟨⟨B_base.threshold.comparisons ++ tail.comparisons⟩, D, ?_, estimates, fun _ => ?_⟩
      · intro e he
        rcases List.mem_append.mp he with base | late
        · exact B_base.threshold_expressions e base
        · exact names.expressions e late
      · exact ⟨tail, names, fun _ _ base late => (RateThreshold.ready_append B_base.threshold tail).mpr ⟨base, late⟩⟩
    · obtain ⟨H, D, names, estimates⟩ :=
        displayedTransitionBound_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K hG hside
      exact ⟨H, D, names, estimates, fun existsNumerical => (numeric existsNumerical).elim⟩
  obtain ⟨H₂, K₂, hH₂, htrans, transitionPaid⟩ := transition
  obtain ⟨κ, κ', hL, hLJ⟩ := displayedRawLoss_join_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
  obtain ⟨S⟩ := displayedRawSourceInput_with_constants F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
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
      exact ⟨s_b, h1, h2, h3', h4, h5, fun z hz hr hv => h6 z hz (h3 hr) hv⟩
    origin := fun i sign j s alpha ha word hw direction q => by
      obtain ⟨sb, hmem, hsign, hband, hjoin, hcost, hprec, hlower, hactive⟩ :=
        S.origin i sign j s alpha ha word hw direction q
      exact ⟨sb, hmem, hsign, hband, hjoin, hcost, hprec, hlower,
        fun z hz hr hv => hactive z hz (h3 hr) hv⟩
    raw_precision_eq := S.precision_eq
    rawThreshold_ready := by
      intro losses estimates
      obtain ⟨sourceTail, sourceNames, sourceReady⟩ := S.numerical_tail losses
      obtain ⟨transitionTail, transitionNames, transitionReady⟩ := transitionPaid estimates
      let tail : RateThreshold m := ⟨transitionTail.comparisons ++ sourceTail.comparisons⟩
      have names : CommonFar A_base tail := transitionNames.append sourceNames
      refine ⟨⟨H₁.comparisons ++ tail.comparisons⟩, (displayedGrowthThreshold_commonFar A_base).append names, ?_⟩
      intro i u base numerical
      obtain ⟨readyGrowth, readyTail⟩ := (RateThreshold.ready_append H₁ tail).mp numerical
      obtain ⟨readyTransition, readySource⟩ := (RateThreshold.ready_append transitionTail sourceTail).mp readyTail
      exact (RateThreshold.ready_append H₁ _).mpr
        ⟨readyGrowth, (RateThreshold.ready_append H₂ S.threshold).mpr
          ⟨transitionReady i u base readyTransition, sourceReady i u base readySource⟩⟩ }⟩

#print axioms displayedBaseRawInput_with_constants

end Hilbert16.ExponentialMonomial
