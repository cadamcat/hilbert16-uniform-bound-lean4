import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.AngularLayerOverlayPrecision
import Hilbert16.CleanRoom.Calculus.LayerChartLeaf
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
/-! # The prescribed rates of planned layer replies

The flag evaluation supplies the same raw germs, lifts, and
chart backgrounds to the differentiated overlay estimates. The
request fixes the source precision before the reply family.
Source: 07-regular.tex:511–641; 03-separation.tex:91–112,149–204;
04-calculus.tex:90–158,455–489.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {D : RealFlagCoordinates F n b}

set_option maxHeartbeats 1600000 in
/-- The exact planned layer replies with working labels in a fixed
finite set share one numerical source rate. -/
theorem layer_plannedBounds_atLabels (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (labels : Finset (Bool × PacketLabel m)) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ Rq : PacketRequest m n k b,
    requestedMainLabels (layerRequestPlan X C hC P word Rq).working ⊆ labels → ∀ (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC P word Rq).working.Refines (O.withItems (layerRequestPlan X C hC P word Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (layerChartExtension P)
      ((A.withItems (layerRequestPlan X C hC P word Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation (layerCore X C hC P word)
      ((A.withItems (layerRequestPlan X C hC P word Rq).working).test i)),
    ∃ (Ev : ∀ i, PacketEvaluation (layerCore X C hC P word)
        ((A.withItems (layerRequestPlan X C hC P word Rq).working).test i))
      (Db : DifferentiatedPacketBounds (A.withItems (layerRequestPlan X C hC P word Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation (layerChartExtension P) (flagChartRegular (layerChartExtension P)) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation (layerCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (layerRequestPlan X C hC P word Rq).working) Db ∧
      ∀ i u, (A.test i).path.start < u → Db.threshold.Ready (A.test i).path u →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  obtain ⟨precision, hprecision, readOverlay⟩ :=
    layer_overlayColumnBounds_atLabels X C hC P word labels
  refine ⟨precision, hprecision, ?_⟩
  intro Rq limited O hO ι A rooms flag
  let W := (layerRequestPlan X C hC P word Rq).working
  let Ow := O.withItems W
  let T := A.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation (layerCore X C hC P word) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation (layerCore X C hC P word) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
        Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
        (∀ i, (Ev i).lift = (flag' i).lift) ∧
        (∀ i, ChartFrameBackgroundEvaluation (layerChartExtension P) (flagChartRegular (layerChartExtension P))
          (Ev i)) ∧
        (∀ t ht, (Db.transition t ht).truncation =
          sourcePrefixTruncation (layerCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((layerCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
        (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        NumericalChartFrameCrossControl T' Db ∧
        ∀ i u, (T'.test i).path.start < u → Db.threshold.Ready (T'.test i).path u →
          SafeColumn (Ev i) Db.threshold Db.constant u := by
    rintro T' rfl flag'
    let R₀ : PacketRequest m n k b := { Rq with
      taylorOrder := Ow.taylorOrder
      backstep := Ow.backstep
      backstep_positive := Ow.backstep_positive
      safeIntervalLength := Ow.safeIntervalLength
      safeIntervalLength_positive := Ow.safeIntervalLength_positive
      collarWindowConstant := Ow.collarWindowConstant
      collarWindowConstant_positive := Ow.collarWindowConstant_positive }
    let Q := (layerRequestPlan X C hC P word R₀).working
    have hOtaylor : 1 ≤ Ow.taylorOrder := by
      rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
      exact (layerRequestPlan_taylorOrder X C hC P word Rq).trans hTaylor
    have hQ : Q = { W with
        taylorOrder := Ow.taylorOrder
        backstep := Ow.backstep
        backstep_positive := Ow.backstep_positive
        safeIntervalLength := Ow.safeIntervalLength
        safeIntervalLength_positive := Ow.safeIntervalLength_positive
        collarWindowConstant := Ow.collarWindowConstant
        collarWindowConstant_positive := Ow.collarWindowConstant_positive } := by
      simpa only [max_eq_left hOtaylor] using layerRequestPlan_columnControls X C hC P word Rq Ow
    have hQP : Q.Refines (W.frameOverlay Ow) := by
      rw [hQ]
      rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, hback, hsmall, hlarge⟩
      exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
        fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
    have htaylor : Q.taylorOrder = (W.frameOverlay Ow).taylorOrder := by rw [hQ]; rfl
    let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    let Tq := T'.weaken hQP htaylor
    have hlarge : Ow.ordinary.larger ⊆ W.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hroom : (W.frameOverlay Ow).ordinary.larger ⊆ (layerChartExtension P).domain :=
      fun _ hz => layerRequestPlan_chart X C hC P word Rq (hlarge hz)
    obtain ⟨H, expr, raw⟩ := layerJet_coverage X C hC P word R₀ Tq.commonBound
      (max Tq.bufferBound Tq.polylogBound) Tq.geometry_error
    have hc : ∀ i, ChartCovered (layerJet X C hC P word) (T'.test i) H :=
      fun i => RequestBoundsRestriction.chartRawCovered_unweaken (T'.test i) hQP
        (by rw [hQ]; rfl) (by rw [hQ]; rfl) (by rw [hQ]; rfl)
        (raw (Tq.test i).errorFromStart
          (RequestBoundsRestriction.chartRooms_weaken hQP
            (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
              (rooms i))) (Tq.geometry_bound i)
          ((Tq.buffer_bound i).trans (le_max_left _ _))
          ((Tq.polylog_bound i).trans (le_max_right _ _)) (Tq.errorFromStart_error_le i))
    obtain ⟨whole, lift, hwhole⟩ := exists_layerSeed_of_flag X C hC P word T' flag' H expr hc hroom
    choose seed hseedLift _terminal preserve hseedDom using
      fun i => (whole i).exists_raw_domains_in_retained_rooms_window
    have window : PacketFamilyCoverage T' seed := by
      obtain ⟨H₀, listed, cover⟩ := hwhole
      exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
    choose E' hE _terminal' using fun i => exists_chartReevaluation_with_terminalLift
      (layerJet X C hC P word) (layerMap_nodes_pos P) (T'.test i) (seed i)
      (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    have covers : T.Covers (layerRequestPlan X C hC P word Rq).comparisons := by
      intro e he
      change e ∈ ([] : List (RateExpression m)) at he
      simp at he
    obtain ⟨bounds, sourcePrecision, joinPrecision, hcross, hcut, hevery, truncations, backgrounds⟩ :=
      readOverlay Rq limited Ow hO ι T
      covers rooms seed E' hE window (by
        intro i sign α z hz
        rw [(hE i).domain] at hz
        obtain ⟨s, j, hj, hz⟩ := hseedDom i sign α z hz
        exact ⟨s, j, hj, (T.test i).weaken_domain_subset
          (PacketRequest.frameOverlay_refines_right hO) hz⟩)
    exact ⟨E', bounds, sourcePrecision, joinPrecision, fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((T'.test i).room_ordinary_range hz).1,
        hroom ((T'.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      truncations, backgrounds, hcut, hcross, hevery⟩
  exact main T (T.weaken_self _).symm flag

end Hilbert16.CleanRoom.JointGrowth
