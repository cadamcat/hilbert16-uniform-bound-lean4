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
import Hilbert16.ExponentialMonomial.DisplayedCore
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
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Raw bounds of displayed monomials with their source factors

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The growth, transition and source estimates retain the identities of the
actual input sources through the common threshold refinement. -/
structure DisplayedBaseRawInputWithOrigins
    (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    extends DisplayedBaseRawInput F C gamma scaleCoeff scaleRep h_src ι A E B where
  origin : ∀ i sign j s alpha ha word hw direction q,
    DisplayedSourceOrigin B.toUniformPacketBounds i sign j rawThreshold
      ((B.joinReserve + 1) / 2) ((rawSources i sign j s alpha ha word hw direction).source q)

/-- Construct the raw input and exact source identities in one selection,
then retain them when growth and transition thresholds are combined.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
theorem displayedBaseRawInput_with_origins (C : PacketCore Tag F n b) (γ : Space m)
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
    Nonempty (DisplayedBaseRawInputWithOrigins C γ scaleCoeff scaleRep
      h_src ι A_base E_base B_base) := by
  obtain ⟨H₁, K₁, hH₁, hgrowth⟩ :=
    displayedRawGrowth_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K hG
  obtain ⟨H₂, K₂, hH₂, htrans⟩ :=
    displayedTransitionBound_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K hG hside
  obtain ⟨κ, κ', hL, hLJ⟩ := displayedRawLoss_join_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
  obtain ⟨S⟩ := displayedRawSourceInput_with_origins F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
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
        fun z hz hr hv => hactive z hz (h3 hr) hv⟩ }⟩

#print axioms displayedBaseRawInput_with_origins

end Hilbert16.ExponentialMonomial
