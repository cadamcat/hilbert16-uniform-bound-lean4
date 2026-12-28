import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundBound
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceLossEvent
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.Retest.FormalArray
/-! # Differentiated bounds of the displayed monomial -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Assemble differentiated bounds on the fixed displayed sources from the
base numerical source-loss event and the raw source certificates.
Source: 04-calculus.tex:315–354,407–452. -/
def displayedDifferentiatedBoundsOfBase (F : FlagSignature m k)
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
    DifferentiatedPacketBounds
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)) :=
  let hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  let T_merged := displayedMergedThreshold B_base N_buf H.rawThreshold
  let C0 : ℝ := max (max B_base.constant H.C_raw) H.C_tr
  have hbase_le : B_base.constant ≤ C0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  { toUniformPacketBounds :=
      displayedUniformBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H
    fixedSourceLossData :=
      displayedFixedSourceLossDataOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H
    sourceLossEvent :=
      displayedFixedSourceLossEventOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H
    background_transition :=
      displayedBackgroundTransitionOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
        T_merged hbase_le
        (fun _ _ hr => displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)
    background_label_transition := fun l sign j α t ht hα hreq =>
      displayedBackgroundLabelTransitionOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base
        B_base T_merged hbase_le
        (fun _ _ hr => displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)
        l sign j α t ht hα hreq
    differentiated_background_join := fun i sign j h l word hw z hz hr =>
      (B_base.differentiated_background_join i sign j h l word (hWQ.2.2.1 hw) z
        ((A_base.test i).weaken_collar_subset hWQ hz)
        (displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr)).trans
        (mul_le_mul_of_nonneg_right hbase_le (Real.exp_nonneg _)) }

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

/-- Raw sources of the displayed raws with their uniform constants and loss
conditions, at their own threshold. -/
structure DisplayedRawSourceInput (κ κ' : ℝ)
    (hL : DisplayedRawLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ') where
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1
  rawSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
    RequestedSourceObject (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign j
      (PacketAtom.raw s α : PacketAtom (displayedCore F C γ scaleCoeff scaleRep)) →
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
    ∀ direction : DefectDirection (n + k),
    SourceDecomposition (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      sign j (PacketAtom.raw s α) word direction threshold
  sourceCount : ℕ
  source_count : ∀ i sign j s α ha word hw direction,
    (rawSources i sign j s α ha word hw direction).count ≤ sourceCount
  precision : ℝ
  precision_positive : 0 < precision
  source_precision : ∀ i sign j s α ha word hw direction q,
    precision ≤ ((rawSources i sign j s α ha word hw direction).source q).precision
  source_cost_lower : ∀ i sign j s α ha word hw direction q,
    precision ≤ ((rawSources i sign j s α ha word hw direction).source q).costLower
  prefactor : ℝ
  source_prefactor : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).prefactor ≤ prefactor
  joinReserve : ℝ
  joinReserve_base : B_base.joinReserve ≤ joinReserve
  joinReserve_lt_one : joinReserve < 1
  source_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ cut : RateThreshold m,
    NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut →
    ∀ i sign j s α ha word hw direction q,
      DisplayedTermLosses F C γ scaleCoeff scaleRep h_src A_base E_base i (.raw s α)
        ((rawSources i sign j s α ha word hw direction).source q)
        (κ * eta) (κ * c + κ') B_base.joinWeight joinReserve cut
  source_base : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = none →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = none ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        threshold.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 →
        z ∈ s_b.active ∧
          ((rawSources i sign j s α ha word hw direction).source q).cost z = s_b.term.cost z
  source_join_base : ∀ i sign j s α ha word hw direction q (j' : Fin m),
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = some j' →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = some j' ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      B_base.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
        joinReserve * (((rawSources i sign j s α ha word hw direction).source q).precision *
          ((rawSources i sign j s α ha word hw direction).source q).costLower) ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        threshold.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 → z ∈ s_b.active

/-- The three raw growth estimates of the displayed raws at one threshold and
constant: on the band room with the entering term, on the own fringe, and on
every base safe column with its entering windows. -/
structure DisplayedRawGrowth (H : RateThreshold m) (K : ℝ) : Prop where
  room : ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
    ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).belowSide →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
    (A_base.test i).InWindow B_base.threshold z.re → H.Ready (A_base.test i).path z.re →
    logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
      sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * (((A_base.test i).geometry.determination sign j).scale j z).re +
        K * (A_base.test i).path.enteringExceptional j
  side : ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
    ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives,
    ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).fringe →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
    (A_base.test i).InWindow B_base.threshold z.re → H.Ready (A_base.test i).path z.re →
    logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
      sign ⟨j.castSucc, α⟩).jet word z) ≤
      K * (((A_base.test i).geometry.determination sign j).scale j z).re
  column : ∀ (i : ι) (u : ℝ), SafeColumn (E_base i) B_base.threshold B_base.constant u →
    (∀ sign (j : Fin m) (α : Space j.val),
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
      z ∈ ((A_base.test i).geometry.room sign j).belowSide → z.re = u →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
      (A_base.test i).InWindow B_base.threshold z.re → H.Ready (A_base.test i).path z.re →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A_base.test i).geometry.determination sign j).scale j z).re) ∧
    (∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
      (A_base.test i).path.scale j u /
          Real.rpow ((A_base.test i).path.referenceLog j u)
            ((A_base.test i).geometry.sidePower + 3) <
        (A_base.test i).path.enteringExceptional j →
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z,
      z ∈ ((A_base.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ ((A_base.test i).geometry.room sign j).domain →
      (A_base.test i).MainDemandAt (displayedMergeRequest F C γ scaleCoeff scaleRep R Q) sign ⟨j.castSucc, α⟩ z →
      (A_base.test i).InWindow B_base.threshold z.re → H.Ready (A_base.test i).path z.re →
      |(A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        (A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).collarWindowConstant *
            Real.log (2 + (A_base.test i).path.enteringExceptional j) →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A_base.test i).geometry.determination sign j).scale j z).re)

/-- Raw growth of the displayed raws (tails and off-path Taylor raws) on the
band room, the own fringe and the base safe columns, from the base growth of
their factors and backgrounds. Source: 04-calculus.tex:101–109,288–306. -/
theorem displayedRawGrowth_at_threshold :
    ∃ K : ℝ, DisplayedRawGrowth F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
      (displayedGrowthThreshold A_base) K := by
  set c := B_base.constant with hcdef
  have hc0 : 0 < c := B_base.constant_positive
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  let keys := (displayedFactorKeys W.labels W.domainUses).toFinset
  set D := displayedRequestConst F C γ keys Q.derivatives with hD
  have hD0 : 0 ≤ D := displayedRequestConst_nonneg F C γ _ _
  have factorRequested {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
      (main : (A_base.test i).MainDemandAt W sign ⟨j.castSucc, α⟩ z)
      {f : Fin m × Space j.val}
      (needed : f ∈ termFactors (displayedTerms C γ sign j α) ∨ f.2 = 0) :
      RequestedBackgroundLabel Q sign j f.2 f.1 :=
    RequestedBackgroundLabel.mono h_src
      (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep main.requestedMainLabel needed)
  have factorAt {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
      (main : (A_base.test i).MainDemandAt W sign ⟨j.castSucc, α⟩ z)
      {f : Fin m × Space j.val}
      (needed : f ∈ termFactors (displayedTerms C γ sign j α) ∨ f.2 = 0) :
      (A_base.test i).BackgroundDemandAt Q f.1 sign ⟨j.castSucc, f.2⟩ z :=
    displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src
      (fun _ _ _ => Set.Subset.rfl) main needed
  have hsub : ∀ {w}, w ∈ Q.derivatives → ∀ v, v.Sublist w → v ∈ Q.derivatives :=
    fun hw v hv => Q.derivatives_sublist _ hw v hv
  -- the bound from a factor growth `G = c X`
  have key : ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ keys →
      ∀ w ∈ Q.derivatives, ∀ z, z ∈ ((A_base.test i).geometry.room sign j).belowSide →
      (displayedGrowthThreshold A_base).Ready (A_base.test i).path z.re → ∀ X : ℝ,
      (((A_base.test i).geometry.determination sign j).scale j z).re ≤ X →
      (∀ f ∈ termFactors (displayedTerms C γ sign j α), ∀ v, v.Sublist w →
        logPlusNorm (((E_base i).backgroundRaw f.1 sign ⟨j.castSucc, f.2⟩).jet v z) ≤ c * X) →
      (∀ l v, v.Sublist w →
        logPlusNorm (((E_base i).backgroundRaw l sign ⟨j.castSucc, 0⟩).jet v z) ≤ c * X) →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet w z) ≤ ((c + 3) * D) * X := by
    intro i sign j α hα w hw z hz hr X hSX hfac hbg
    have hone := (displayedGrowth_point A_base i hz hr).1
    have hX : 1 ≤ X := hone.trans hSX
    have hb := displayedRaw_logPlusNorm_le F C γ scaleCoeff scaleRep h_src A_base E_base i sign j α
      w hz hr (by positivity : (0 : ℝ) ≤ c * X) hfac hbg
    have ha := displayedTermConst_le_request F C γ hα hw
    have ha0 := displayedTermConst_nonneg F C γ sign j α w.length
    refine hb.trans ?_
    calc displayedTermConst F C γ sign j α w.length *
          (c * X + (((A_base.test i).geometry.determination sign j).scale j z).re + 1)
        ≤ D * ((c + 3) * X) := mul_le_mul ha (by nlinarith) (by positivity) hD0
      _ = ((c + 3) * D) * X := by ring
  refine ⟨(c + 3) * D, ⟨?_, ?_, ?_⟩⟩
  · intro i sign j α w hw z hz main hrB hr
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have h := key i sign j α (List.mem_toFinset.mpr (mem_displayedFactorKeys main.requestedMainLabel)) w ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) z hz hr
      ((((A_base.test i).geometry.determination sign j).scale j z).re +
        (A_base.test i).path.enteringExceptional j) (by linarith)
      (fun f hf v hv => by
        have := B_base.background_raw_growth i sign j f.2 f.1
          (factorRequested main (Or.inl hf)) v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv) z hz
          hrB (factorAt main (Or.inl hf))
        linarith)
      (fun l v hv => by
        have := B_base.background_raw_growth i sign j 0 l
          (factorRequested main (f := (l, 0)) (Or.inr rfl)) v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv)
          z hz hrB (factorAt main (f := (l, 0)) (Or.inr rfl))
        linarith)
    linarith
  · intro i sign j α w hw z hz main hrB hr
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    exact key i sign j α (List.mem_toFinset.mpr (mem_displayedFactorKeys main.requestedMainLabel)) w ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) z hzb hr _ le_rfl
      (fun f hf v hv => B_base.background_raw_side i sign j f.2 f.1
        (factorRequested main (Or.inl hf)) v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv) z hz
        hrB (factorAt main (Or.inl hf)))
      (fun l v hv => B_base.background_raw_side i sign j 0 l
        (factorRequested main (f := (l, 0)) (Or.inr rfl)) v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv)
        z hz hrB (factorAt main (f := (l, 0)) (Or.inr rfl)))
  · intro i u hcol
    refine ⟨fun sign j α w hw z hz hzu main hrB hr => ?_,
      fun sign j hj α hent w hw z hzc hzd main hrB hr hwin => ?_⟩
    · exact key i sign j α (List.mem_toFinset.mpr (mem_displayedFactorKeys main.requestedMainLabel)) w ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) z hz hr _ le_rfl
        (fun f hf v hv => hcol.background_growth sign j f.2 f.1
          (factorRequested main (Or.inl hf)) v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv) z hz
          hzu hrB (factorAt main (Or.inl hf)))
        (fun l v hv => hcol.background_growth sign j 0 l
          (factorRequested main (f := (l, 0)) (Or.inr rfl)) v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv)
          z hz hzu hrB (factorAt main (f := (l, 0)) (Or.inr rfl)))
    · have hzb := entering_collar_belowSide (A_base.test i).geometry hj hzc hzd
      exact key i sign j α (List.mem_toFinset.mpr (mem_displayedFactorKeys main.requestedMainLabel)) w ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) z hzb hr _ le_rfl
        (fun f hf v hv => hcol.background_entering sign j hj f.2 f.1
          (factorRequested main (Or.inl hf)) hent v (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv)
          z hzc hzd hrB (factorAt main (Or.inl hf)) hwin)
        (fun l v hv => hcol.background_entering sign j hj 0 l
          (factorRequested main (f := (l, 0)) (Or.inr rfl)) hent v
          (hsub ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv) z hzc hzd hrB (factorAt main (f := (l, 0)) (Or.inr rfl)) hwin)

/-- The displayed raw bounds use common comparisons of the base family. -/
theorem displayedRawGrowth_exists (_hG : PacketLabelGrowth A_base E_base
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K) :
    ∃ (H : RateThreshold m) (K : ℝ),
      (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      DisplayedRawGrowth F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base H K := by
  obtain ⟨bound, growth⟩ :=
    displayedRawGrowth_at_threshold F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
  exact ⟨displayedGrowthThreshold A_base, bound, displayedGrowthThreshold_expressions A_base, growth⟩

theorem displayedTerminalUseDomain_leaf (u : PacketDomainUse m) (hbg : u.backgroundNode = none)
    (hm : u.label.1.val = m) :
    displayedTerminalUseDomain F C γ scaleCoeff scaleRep u =
      (displayedCoeff F C γ scaleCoeff scaleRep u.sign (castLeaf u.label hm)).domain := by
  simp [displayedTerminalUseDomain, hbg, dite_eq_left hm]

/-- The leaf raws of the displayed monomial (ordinary coefficients) have jets
bounded on their domains, uniformly over the family: the ordinary values of the
tests on the band rooms lie in the ordinary room of the source request, inside
a compact subset of the coefficient domains of the requested leaf labels.
Source: 04-calculus.tex:315–354; 03-separation.tex:62–92. -/
theorem displayedLeafRaw_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (sign : Bool) (ν : Space m),
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).RequestedMainLabel sign (PacketLabel.leaf m ν) →
      ∀ word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives, ∀ z : ℂ,
      z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).domain sign
        (PacketLabel.leaf m ν) →
      logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
        sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  let Labels := (displayedFactorKeys W.labels W.domainUses).toFinset
  obtain ⟨K, hK, hKS, hlargerK⟩ := displayedSourceRoom_larger_subset_compact
    F C γ scaleCoeff scaleRep R
  have hQK : ∀ w ∈ Q.ordinary.larger, w ∈ K := fun w hw =>
    hlargerK (h_src.2.2.2.2.2.2.2.2.2.2.2.2.1 hw)
  have hKdom : ∀ (sign : Bool) (α : PacketLabel m) (hα : α.1.val = m), (sign, α) ∈ Labels →
      K ⊆ (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α hα)).domain := by
    intro sign α hα hν w hw
    have key : (sign, α) ∈ displayedFactorKeys W.labels W.domainUses := List.mem_toFinset.mp hν
    rcases List.mem_append.mp key with announced | literal
    · have hmem : displayedLabelUse C (sign, α) ∈ displayedRoomUses F C γ scaleCoeff R :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, announced, rfl⟩)
      have fit := displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep hmem (hKS hw).2
      rw [displayedTerminalUseDomain_leaf F C γ scaleCoeff scaleRep _ rfl hα] at fit
      exact fit
    · obtain ⟨v, membership, same⟩ := List.mem_map.mp literal
      obtain ⟨used, kind⟩ := List.mem_filter.mp membership
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have hmem : v ∈ displayedRoomUses F C γ scaleCoeff R := List.mem_append_left _ used
      have fit := displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep hmem (hKS hw).2
      rw [displayedTerminalUseDomain_leaf F C γ scaleCoeff scaleRep _ (of_decide_eq_true kind) hα] at fit
      exact fit
  let f : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)) → ℝ := fun x =>
    if hx : x.1 ∈ Labels ∧ x.1.2.1.val = m then
      max 1 (Hilbert16.PacketCalculus.ordinaryCoefficient_jet_bounded (k := k)
        (displayedCoeff F C γ scaleCoeff scaleRep x.1.1 (castLeaf x.1.2 hx.2)) hK
        (hKdom x.1.1 x.1.2 hx.2 hx.1) x.2).choose
    else 1
  have hf1 : ∀ x, 1 ≤ f x := fun x => by
    simp only [f]; split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨∑ x ∈ Labels ×ˢ Q.derivatives, Real.log (f x),
    Finset.sum_nonneg fun x _ => Real.log_nonneg (hf1 x), ?_⟩
  intro i sign ν hν word hw z hd
  have hlab : (sign, PacketLabel.leaf m ν) ∈ Labels :=
    List.mem_toFinset.mpr (mem_displayedFactorKeys hν)
  have hxm : (PacketLabel.leaf m ν).1.val = m := rfl
  have hzroom : ∃ j, z ∈ ((A_base.test i).geometry.room sign j).domain := by
    have h := hd.1.1.2
    unfold displayedLabelRoom at h
    split at h
    · rename_i hlt
      exact absurd hlt (by simp [PacketLabel.leaf])
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact ⟨j, (A_base.test i).weaken_domain_subset
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) hj⟩
  obtain ⟨j, hzj⟩ := hzroom
  have hordK : (A_base.test i).ordinary.value z ∈ K :=
    hQK _ ((A_base.test i).room_ordinary_range hzj).2
  have hproj : ordinaryProjection ((A_base.test i).input z) = (A_base.test i).ordinary.value z := by
    funext j'
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  have h0 : (PacketLabel.leaf m ν).1.val ≠ 0 := by
    have := C.firstBand.isLt
    simp [PacketLabel.leaf]
    omega
  have hraw := displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign (PacketLabel.leaf m ν) hxm h0
  let E' := displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)
  have hdom : (A_base.test i).input z ∈ (ordinaryLifted Tag k (displayedCoeff F C γ scaleCoeff scaleRep
      sign (castLeaf (PacketLabel.leaf m ν) hxm))).domain
        ((E'.raw sign (PacketLabel.leaf m ν)).lift) := by
    change ordinaryProjection ((A_base.test i).input z) ∈ (displayedCoeff F C γ scaleCoeff scaleRep
      sign (castLeaf (PacketLabel.leaf m ν) hxm)).domain
    rw [hproj]
    exact hKdom sign _ hxm hlab hordK
  have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw (E'.raw sign (PacketLabel.leaf m ν)) hd
    ((E'.raw sign (PacketLabel.leaf m ν)).lift) rfl hdom word
  have hspec := (Hilbert16.PacketCalculus.ordinaryCoefficient_jet_bounded (k := k)
    (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf (PacketLabel.leaf m ν) hxm)) hK
    (hKdom sign _ hxm hlab) word).choose_spec ((A_base.test i).input z) (by rw [hproj]; exact hordK)
  have hfx : f ((sign, PacketLabel.leaf m ν), word) =
      max 1 (Hilbert16.PacketCalculus.ordinaryCoefficient_jet_bounded (k := k)
        (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf (PacketLabel.leaf m ν) hxm)) hK
        (hKdom sign _ hxm hlab) word).choose := by
    simp only [f]
    rw [dif_pos ⟨hlab, hxm⟩]
  have hle : logPlusNorm ((E'.raw sign (PacketLabel.leaf m ν)).jet word z) ≤
      Real.log (f ((sign, PacketLabel.leaf m ν), word)) := by
    rw [hjet]
    unfold logPlusNorm
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_
    rw [hfx]
    exact max_le_max le_rfl hspec
  refine hle.trans ?_
  exact Finset.single_le_sum (f := fun x => Real.log (f x)) (fun x _ => Real.log_nonneg (hf1 x))
    (Finset.mem_product.mpr ⟨hlab, ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw)⟩)

/-- Leaf: the displayed raws are loss-controlled wherever the base factors
are. A displayed raw is a finite sum of Taylor terms: a coefficient, base
background-atlas raws, `exp (∑ p_l b_l)` with `p_l ∈ ℕ` at dependent nodes
`l ≥ band`, and `exp (-∑ μ_l Z_l)`; at a point where the base raws,
backgrounds and current scales have logarithmic size at most `X`, the
dependency identity `b_l = L_l - ∑_{q>l} a_{lq} Z_q` bounds `Re b_l` by a
multiple of `X`, so every jet has logarithmic size at most `κ X + κ'`. Leaf
labels are ordinary coefficients, bounded on the compact closure of the
ordinary room.
Source: 04-calculus.tex:305–310,315–354,407–415. -/
theorem displayedRawLoss_exists :
    ∃ κ κ' : ℝ, DisplayedRawLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ' := by
  classical
  obtain ⟨Ml, hMl0, hleaf⟩ := displayedLeafRaw_bounded F C γ scaleCoeff scaleRep h_src ι A_base E_base
  have hcB := A_base.commonBound_positive
  set Bf : ℝ := (Q.taylorOrder + 2 : ℝ) * A_base.commonBound *
    (1 + A_base.commonBound ^ 2) ^ (Q.taylorOrder + 1) with hBfdef
  have hBf : 0 ≤ Bf := by positivity
  let W := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  let keys := (displayedFactorKeys W.labels W.domainUses).toFinset
  set D := displayedRequestConst F C γ keys Q.derivatives with hDdef
  have hD0 : 0 ≤ D := displayedRequestConst_nonneg F C γ _ _
  have hreqQ : ∀ {sign j α l},
      RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep R) sign j α l →
      RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hbn, hlab⟩
    exact ⟨u, h_src.2.2.2.1 u hu, hs, hbn, hlab⟩
  refine ⟨max 1 (2 * D), D * (Bf + 1) + Ml, ⟨le_max_left _ _, by positivity, ?_⟩⟩
  intro eta c heta hc i sign j z U hz hB sign' α demand word hw hd
  have hα := demand.requestedMainLabel
  set X := eta * U + c with hXdef
  have hX : 0 ≤ X :=
    le_trans (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)) (hB.2 sign j j le_rfl hz)
  have hκ := le_max_right 1 (2 * D)
  obtain ⟨d, β⟩ := α
  by_cases hdm : d.val < m
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin m, d = j'.castSucc := ⟨⟨d.val, hdm⟩, Fin.ext rfl⟩
    have hzr : z ∈ ((A_base.test i).geometry.room sign' j').domain := by
      have h := PacketEvaluation.mem_room_of_mem_lossDomain (α := ⟨j'.castSucc, β⟩) (by simp) hd
      exact (A_base.test i).weaken_domain_subset
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) h
    have hsub : ∀ v, v.Sublist word → v ∈ Q.derivatives :=
      fun v hv => Q.derivatives_sublist _ ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw) v hv
    have main := demand.resolve_right (fun terminal => (Nat.ne_of_lt j'.isLt) terminal.1)
    have hx := hd
    unfold PacketEvaluation.lossDomain at hx
    rw [dif_pos (show j'.castSucc.val < m from j'.isLt)] at hx
    have hdomf := displayed_factor_mem F C γ scaleCoeff scaleRep h_src (E_base i)
      (sign := sign') (j := j') (α := β) hx.2
    have hY0 : 0 ≤ X + Bf := add_nonneg hX hBf
    have hb := displayedRaw_jet_le F C γ scaleCoeff scaleRep h_src (E_base i) sign' j' β hzr word
      hX hY0
      (fun f hf v hv => norm_le_exp_of_logPlusNorm (hB.1.2.1 sign' j' f.2 f.1
        (hreqQ (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep hα (Or.inl hf))) v (hsub v hv)
        (displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src (fun _ _ _ => Set.Subset.rfl) main (Or.inl hf))
        (hdomf f hf)))
      (fun l v hv => by
        rw [← (E_base i).background_zero_value l sign' j' v z hzr]
        exact norm_le_exp_of_logPlusNorm (hB.1.2.1 sign' j' 0 l
          (hreqQ (displayedFactor_requested_of_occurrence F C γ scaleCoeff scaleRep hα (f := (l, 0)) (Or.inr rfl))) v (hsub v hv)
          (displayed_background_at_occurrence F C γ scaleCoeff scaleRep h_src (fun _ _ _ => Set.Subset.rfl) main
          (f := (l, 0)) (Or.inr rfl))
        ((E_base i).background_zero_prefix l sign' j' hzr)))
      (fun l hl => by
        have h5 := hB.2 sign' j' l hl hzr
        have habs := abs_nonneg (((A_base.test i).geometry.determination sign' j').scale l z).re
        have hlp : logPlusNorm (((A_base.test i).geometry.determination sign' j').scale l z) ≤ X := by
          linarith
        exact (norm_le_exp_of_logPlusNorm hlp).trans (Real.exp_le_exp.mpr (by linarith)))
      (fun _ _ l _ => (Complex.re_le_norm _).trans
        ((norm_band_background_le_room A_base i sign' j' l hzr).trans (by linarith)))
      (fun l hl => by
        have h5 := hB.2 sign' j' l hl hzr
        have := logPlusNorm_nonneg (((A_base.test i).geometry.determination sign' j').scale l z)
        linarith)
    have hle := hb.trans (taylorGrowthBound_le_displayedTermConst F C γ sign' j' β word.length hX hY0)
    have hDt := displayedTermConst_le_request F C γ (List.mem_toFinset.mpr (mem_displayedFactorKeys hα))
      ((displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src).2.2.1 hw)
    have hDt0 := displayedTermConst_nonneg F C γ sign' j' β word.length
    have hlog : logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
        (E_base i)).raw sign' ⟨j'.castSucc, β⟩).jet word z) ≤
        displayedTermConst F C γ sign' j' β word.length * (X + (X + Bf) + 1) := by
      unfold logPlusNorm
      have h1 : max 1 ‖((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i)).raw
          sign' ⟨j'.castSucc, β⟩).jet word z‖ ≤ Real.exp (displayedTermConst F C γ sign' j' β
            word.length * (X + (X + Bf) + 1)) :=
        max_le (Real.one_le_exp (mul_nonneg hDt0 (by linarith))) hle
      calc _ ≤ Real.log (Real.exp (displayedTermConst F C γ sign' j' β word.length *
            (X + (X + Bf) + 1))) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
        _ = _ := Real.log_exp _
    have h2 : displayedTermConst F C γ sign' j' β word.length * (X + (X + Bf) + 1) ≤
        D * (X + (X + Bf) + 1) := mul_le_mul_of_nonneg_right hDt (by linarith)
    nlinarith
  · obtain rfl : d = Fin.last m := Fin.ext (by have := d.isLt; simp only [Fin.val_last]; omega)
    have h : logPlusNorm (((displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src
        (E_base i)).raw sign' ⟨Fin.last m, β⟩).jet word z) ≤ Ml := hleaf i sign' β hα word hw z
          (PacketEvaluation.mem_domain_of_mem_lossDomain (Nat.lt_irrefl m) hd)
    have : 0 ≤ max 1 (2 * D) * X := mul_nonneg (by linarith) hX
    nlinarith

end RawInputLeaves

end Hilbert16.ExponentialMonomial
