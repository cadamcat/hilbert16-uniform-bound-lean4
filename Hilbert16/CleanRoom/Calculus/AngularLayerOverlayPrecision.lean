import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsOfCutoff
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChartLabelSourceRates
import Hilbert16.CleanRoom.Calculus.AngularLayerPathSourceRate
import Hilbert16.CleanRoom.Calculus.AngularLayerSources
import Hilbert16.CleanRoom.Calculus.AngularRawBoundsPrecision
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ColumnControls
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
/-! # The source precision of the layer column estimates

The layer plan can change its column controls without changing the
finite labels used to choose the defect rate. The resulting overlay
bounds retain the raw precision and the chart's unit join precision,
together with the transition cuts and safe columns.
Source: 07-regular.tex:511–641; 03-separation.tex:91–112,149–204;
04-calculus.tex:90–158,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open private layer_columnRequested_logJetBound layer_columnScaleDomination
  from Hilbert16.OneRateLayers.Pending.LayerColumnCertificate

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A fixed finite set of working labels pays one positive source floor
on all layer overlays whose labels lie in that set. -/
theorem layer_overlayRawBounds_atLabels (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (R' : PacketRequest m n k b),
    requestedMainLabels (layerRequestPlan X C hC A word R').working ⊆ labels → ∀ (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (_hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1),
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.sourcePrecision = precision ∧ bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      ∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨rate, hrate, readRate⟩ :=
    layer_weightedDefect_rate_of_labels X C hC A word labels
  refine ⟨min rate 1, lt_min hrate one_pos, ?_⟩
  intro R' limited O hO ι T hT hrooms seed E' hE window Hextra hHextra
  let W := (layerRequestPlan X C hC A word R').working
  let P := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ : PacketRequest m n k b := { R' with
    taylorOrder := O.taylorOrder
    safeIntervalLength := O.safeIntervalLength
    safeIntervalLength_positive := O.safeIntervalLength_positive
    collarWindowConstant := O.collarWindowConstant
    collarWindowConstant_positive := O.collarWindowConstant_positive
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  let Q := (layerRequestPlan X C hC A word R₀).working
  have hOtaylor : 1 ≤ O.taylorOrder := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
    exact (layerRequestPlan_taylorOrder X C hC A word R').trans hTaylor
  have hQ : Q = { W with
      taylorOrder := O.taylorOrder
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive
      backstep := O.backstep
      backstep_positive := O.backstep_positive } := by
    simpa only [max_eq_left hOtaylor] using
      layerRequestPlan_columnControls X C hC A word R' O
  have hQP : Q.Refines P := by
    rw [hQ]
    rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, _, hsmall, hlarge⟩
    exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
      fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
  have htaylor : Q.taylorOrder = P.taylorOrder := by rw [hQ]; rfl
  let Tq := T'.weaken hQP htaylor
  have windowQ : PacketFamilyCoverage Tq (fun i => (seed i).weaken hQP) := by
    obtain ⟨H, expr, covered⟩ := window
    exact ⟨H, expr, covered⟩
  have hEq : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      (Tq.test i) ((seed i).weaken hQP) ((E' i).weaken hQP) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hgrowth := layer_eventualGrowth X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq
  have hextra : EventuallyInThreshold Tq (fun _ H =>
      ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons) :=
    ⟨0, Hextra, hHextra, fun _ _ _ h => h⟩
  have hlabelSubset : requestedMainLabels Q ⊆ labels := by
    rw [hQ]
    exact limited
  have roomQ : ∀ i, ChartTestRooms (layerChartExtension A) (Tq.test i) := fun i =>
    RequestBoundsRestriction.chartRooms_weaken hQP
      (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO) (hrooms i))
  have defect := readRate R₀ hlabelSubset Tq (fun i => (seed i).weaken hQP)
    (fun i => (E' i).weaken hQP) roomQ hEq
  have sources := layer_sources_of_defect_with_precision X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) roomQ hEq windowQ hrate defect
  obtain ⟨raw, htr, rawPrecision, hevery, hretained⟩ := exists_rawPacketBounds_planned_with_precision Tq
    (fun i => (E' i).weaken hQP)
    (fun i sign r _ => chartNormalization ((E' i).weaken hQP) sign r)
    (layerRequestPlan X C hC A word R₀).truncation
    (eventually_scale_large Tq)
    (eventuallyInThreshold_mono hgrowth fun _ _ h =>
      ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (layer_eventualTransitions X C hC A word R₀ Tq
      (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq windowQ)
    (min rate 1) sources
    _ (eventuallyInThreshold_and Tq
      (eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2) hextra)
  have hlabels : Q.labels = P.labels := by rw [hQ]; rfl
  have hwords : Q.derivatives = P.derivatives := by rw [hQ]; rfl
  have htransitions : Q.transitions = P.transitions := by rw [hQ]; rfl
  have hnormalizations : Q.normalizations = P.normalizations := by rw [hQ]; rfl
  have hinterval : Q.safeIntervalLength = P.safeIntervalLength := by rw [hQ]; rfl
  have hcollar : Q.collarWindowConstant = P.collarWindowConstant := by rw [hQ]; rfl
  have hback : Q.backstep = P.backstep := by rw [hQ]; rfl
  obtain ⟨bounds, _, hthreshold, precisionEq, hbounds, htrunc⟩ := rawPacketBounds_unweaken_truncation_with_precision hQP htaylor hlabels hwords
    htransitions hnormalizations hinterval hcollar hback
      (by rw [hQ]; rfl) T' E' raw
  exact ⟨bounds, precisionEq.trans rawPrecision, hbounds hevery, by simpa only [hthreshold] using hretained,
    fun t ht => (htrunc t ht).trans (htr t _)⟩

/-- The same layer overlay keeps a separate numerical precision at each label,
even when new labels, words, or orders are added to the request. -/
theorem layer_overlayRawBounds_atLabelRates (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    : ∃ rate : Bool × PacketLabel m → ℝ, (∀ l, 0 < rate l) ∧
    ∀ (R' : PacketRequest m n k b) (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (_hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1),
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation
        (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ i sign j α hα word' hw direction q,
        let t := (bounds.sources i sign j α hα word' hw direction).source q
        min (rate (sign, ⟨j.castSucc, α⟩)) 1 ≤ t.precision ∧
          min (rate (sign, ⟨j.castSucc, α⟩)) 1 ≤ t.costLower := by
  classical
  obtain ⟨rate, hrate, readRate⟩ := layer_weightedDefect_labelRates X C hC A word
  refine ⟨rate, hrate, ?_⟩
  intro R' O hO ι T hT hrooms seed E' hE window Hextra hHextra
  let W := (layerRequestPlan X C hC A word R').working
  let P := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ : PacketRequest m n k b := { R' with
    taylorOrder := O.taylorOrder
    safeIntervalLength := O.safeIntervalLength
    safeIntervalLength_positive := O.safeIntervalLength_positive
    collarWindowConstant := O.collarWindowConstant
    collarWindowConstant_positive := O.collarWindowConstant_positive
    backstep := O.backstep
    backstep_positive := O.backstep_positive }
  let Q := (layerRequestPlan X C hC A word R₀).working
  have hOtaylor : 1 ≤ O.taylorOrder := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
    exact (layerRequestPlan_taylorOrder X C hC A word R').trans hTaylor
  have hQ : Q = { W with
      taylorOrder := O.taylorOrder
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive
      backstep := O.backstep
      backstep_positive := O.backstep_positive } := by
    simpa only [max_eq_left hOtaylor] using
      layerRequestPlan_columnControls X C hC A word R' O
  have hQP : Q.Refines P := by
    rw [hQ]
    rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, _, hsmall, hlarge⟩
    exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
      fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
  have htaylor : Q.taylorOrder = P.taylorOrder := by rw [hQ]; rfl
  let Tq := T'.weaken hQP htaylor
  have windowQ : PacketFamilyCoverage Tq (fun i => (seed i).weaken hQP) := by
    obtain ⟨H, expr, covered⟩ := window
    exact ⟨H, expr, covered⟩
  have hEq : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      (Tq.test i) ((seed i).weaken hQP) ((E' i).weaken hQP) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hgrowth := layer_eventualGrowth X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq
  have hextra : EventuallyInThreshold Tq (fun _ H =>
      ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons) :=
    ⟨0, Hextra, hHextra, fun _ _ _ h => h⟩
  let lbl := insert none ((requestedMainLabels Q).image some)
  have finite : lbl.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  let localRate : Option (Bool × PacketLabel m) → ℝ := fun l => l.elim 1 rate
  let floor := lbl.inf' finite localRate
  have floorPos : 0 < floor := (Finset.lt_inf'_iff _).mpr (fun l _ => by
    cases l with
    | none => exact one_pos
    | some l => exact hrate l)
  have lower (l : Bool × PacketLabel m) (hl : l ∈ requestedMainLabels Q) : floor ≤ rate l :=
    Finset.inf'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hl))
  have roomQ : ∀ i, ChartTestRooms (layerChartExtension A) (Tq.test i) := fun i =>
    RequestBoundsRestriction.chartRooms_weaken hQP
      (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO) (hrooms i))
  have defect := readRate R₀ Tq (fun i => (seed i).weaken hQP)
    (fun i => (E' i).weaken hQP) roomQ hEq
  have sources := layer_sources_of_defect_at_rates X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) roomQ hEq windowQ rate floorPos lower defect
  obtain ⟨raw, htr, _, ⟨hevery, hretained⟩, measured⟩ := exists_rawPacketBounds_planned_atLabelRates Tq
    (fun i => (E' i).weaken hQP)
    (fun i sign r _ => chartNormalization ((E' i).weaken hQP) sign r)
    (layerRequestPlan X C hC A word R₀).truncation
    (eventually_scale_large Tq)
    (eventuallyInThreshold_mono hgrowth fun _ _ h =>
      ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (layer_eventualTransitions X C hC A word R₀ Tq
      (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq windowQ)
    (min floor 1) (fun l => min (rate l) 1) sources
    _ (eventuallyInThreshold_and Tq
      (eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2) hextra)
  have hlabels : Q.labels = P.labels := by rw [hQ]; rfl
  have hwords : Q.derivatives = P.derivatives := by rw [hQ]; rfl
  have htransitions : Q.transitions = P.transitions := by rw [hQ]; rfl
  have hnormalizations : Q.normalizations = P.normalizations := by rw [hQ]; rfl
  have hinterval : Q.safeIntervalLength = P.safeIntervalLength := by rw [hQ]; rfl
  have hcollar : Q.collarWindowConstant = P.collarWindowConstant := by rw [hQ]; rfl
  have hback : Q.backstep = P.backstep := by rw [hQ]; rfl
  obtain ⟨bounds, _, hthreshold, _, hbounds, htrunc, paid⟩ :=
    rawPacketBounds_unweaken_atLabelRates hQP htaylor hlabels hwords htransitions
      hnormalizations hinterval hcollar hback (by rw [hQ]; rfl) T' E' raw (fun l => min (rate l) 1) measured
  exact ⟨bounds, hbounds hevery, by simpa only [hthreshold] using hretained,
    fun t ht => (htrunc t ht).trans (htr t _), paid⟩

/-- The selected request is a special case of the fixed finite label set. -/
theorem layer_overlayRawBounds_with_precision (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (_hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1),
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.sourcePrecision = precision ∧ bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      ∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨precision, positive, read⟩ :=
    layer_overlayRawBounds_atLabels X C hC A word (requestedMainLabels (layerRequestPlan X C hC A word R').working)
  exact ⟨precision, positive, read R' Finset.Subset.rfl⟩

/-- The full column estimates preserve the label set's common source
precision and the original seam precision on the same overlays. -/
private theorem layer_overlayColumnBounds_of_rawRates (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (rate : Bool × PacketLabel m → ℝ) (P : ℝ → Prop)
    (rawReply : ∀ (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) →
      ∃ (B : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E'),
        P B.sourcePrecision ∧ B.EveryColumn ∧
        (∀ e ∈ H.comparisons, e ∈ B.threshold.comparisons) ∧
        (∀ t ht, (B.transition t ht).truncation = sourcePrefixTruncation
          (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
        ∀ i sign j α hα w hw direction q,
          let src := (B.sources i sign j α hα w hw direction).source q
          rate (sign, ⟨j.castSucc, α⟩) ≤ src.precision ∧ rate (sign, ⟨j.castSucc, α⟩) ≤ src.costLower) :
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      P bounds.sourcePrecision ∧ bounds.joinPrecision = 1 ∧
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget) ∧
      ∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        chartAtomRate bounds.sourcePrecision rate s.atom ≤ s.term.precision ∧
          chartAtomRate bounds.sourcePrecision rate s.atom ≤ s.term.costLower := by
  let W := (layerRequestPlan X C hC A word R').working
  let W' := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hlarge : O.ordinary.larger ⊆ W.ordinary.larger := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  have hroom : W'.ordinary.larger ⊆ (layerChartExtension A).domain :=
    fun _ hz => layerRequestPlan_chart X C hC A word R' (hlarge hz)
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ W'.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ W'.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (layerChartExtension A).background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := layerRequestPlan_background_bounded X C hC A word R'
    exact ⟨M, fun l w hw x hx => hM l w hw x (hlarge hx)⟩
  obtain ⟨Kr, hKr, Hraw, hHraw, hraw⟩ :=
    layer_columnRequested_logJetBound X C hC A word R' O hO T hrooms E' hdom
  obtain ⟨Hcov, hHcov, coverage⟩ := window
  let Hall : RateThreshold m := ⟨Hraw.comparisons ++ Hcov.comparisons⟩
  have listed : ∀ e ∈ Hall.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 :=
    fun e he => (List.mem_append.mp he).elim (hHraw e) (hHcov e)
  obtain ⟨raw, rawPrecision, hevery, retained, rawTrunc, measured⟩ := rawReply Hall listed
  have hretained : ∀ e ∈ Hraw.comparisons, e ∈ raw.threshold.comparisons :=
    fun e he => retained e (List.mem_append_left _ he)
  have cover : ∀ i (z : ℂ), (T'.test i).InWindow raw.threshold z.re →
      (T'.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
    fun i z time => coverage i z ⟨time.1, fun e he => time.2 e (retained e (List.mem_append_right _ he))⟩
  obtain ⟨bounds, transitionTrunc, backgroundTrunc, hsafe, hthreshold, _, hcut, sourceEq, joinEq,
    _, _, _, paid⟩ := exists_chartBounds_of_rawBounds_atLabelRates (layerJet X C hC A word)
    (layerMap_nodes_pos A) T' seed E' hE hroom hjets raw rate measured
    cover
    (layerRequestPlan X C hC A word R').backgroundTruncation
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (layerRequestPlan X C hC A word R').backgroundTruncation_terms
  have hscale := fun (hready : ∀ i u,
      bounds.threshold.Ready (T.test i).path u → Hraw.Ready (T.test i).path u) =>
    layer_columnScaleDomination X C hC A word R' O hO T hrooms seed E' hE hdom
      bounds Kr hKr Hraw hready hraw
  have hready : ∀ i u, bounds.threshold.Ready (T.test i).path u →
      Hraw.Ready (T.test i).path u := by
    intro i u hu e he
    rw [hthreshold] at hu
    exact hu e (hretained e he)
  exact ⟨bounds, sourceEq ▸ rawPrecision, joinEq,
    ⟨numericalChartFrameEnteringCosts_of_cutoff T' bounds hcut, hscale hready⟩,
    hcut, hsafe hevery, fun t ht => (transitionTrunc t ht).trans (rawTrunc t ht), backgroundTrunc,
    fun s => by simpa only [sourceEq] using paid s⟩

/-- The full column estimates at one common rate for the fixed set of labels. -/
theorem layer_overlayColumnBounds_atLabels (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (R' : PacketRequest m n k b),
    requestedMainLabels (layerRequestPlan X C hC A word R').working ⊆ labels → ∀ (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain),
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.sourcePrecision = precision ∧ bounds.joinPrecision = 1 ∧
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  obtain ⟨precision, positive, mkRaw⟩ := layer_overlayRawBounds_atLabels X C hC A word labels
  refine ⟨precision, positive, ?_⟩
  intro R' limited O hO ι T hT hrooms seed E' hE window hdom
  obtain ⟨bounds, sourcePrecision, joinPrecision, cross, cutoff, safe, cuts, background, _⟩ :=
    layer_overlayColumnBounds_of_rawRates X C hC A word R' O hO ι T hT hrooms seed E' hE window hdom
      (fun _ => precision) (fun r => r = precision) (fun H listed => by
        obtain ⟨raw, eq, every, retained, cuts⟩ := mkRaw R' limited O hO ι T hT hrooms seed E' hE window H listed
        refine ⟨raw, eq, every, retained, cuts, fun i sign j α hα w hw d q => ?_⟩
        rw [← eq]
        exact ⟨raw.source_precision i sign j α hα w hw d q, raw.source_cost_lower i sign j α hα w hw d q⟩)
  exact ⟨bounds, sourcePrecision, joinPrecision, cross, cutoff, safe, cuts, background⟩

/-- The full column estimates retain the individual rate of each main raw label. -/
theorem layer_overlayColumnBounds_atLabelRates (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    : ∃ rate : Bool × PacketLabel m → ℝ, (∀ l, 0 < rate l) ∧
    ∀ (R' : PacketRequest m n k b) (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain),
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.joinPrecision = 1 ∧
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget) ∧
      ∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        chartAtomRate bounds.sourcePrecision (fun l => min (rate l) 1) s.atom ≤ s.term.precision ∧
          chartAtomRate bounds.sourcePrecision (fun l => min (rate l) 1) s.atom ≤ s.term.costLower := by
  obtain ⟨rate, positive, mkRaw⟩ := layer_overlayRawBounds_atLabelRates X C hC A word
  refine ⟨rate, positive, ?_⟩
  intro R' O hO ι T hT hrooms seed E' hE window hdom
  obtain ⟨bounds, _, joinPrecision, cross, cutoff, safe, cuts, background, paid⟩ :=
    layer_overlayColumnBounds_of_rawRates X C hC A word R' O hO ι T hT hrooms seed E' hE window hdom
      (fun l => min (rate l) 1) (fun _ => True) (fun H listed => by
        obtain ⟨raw, every, retained, cuts, paid⟩ := mkRaw R' O hO ι T hT hrooms seed E' hE window H listed
        exact ⟨raw, trivial, every, retained, cuts, paid⟩)
  exact ⟨bounds, joinPrecision, cross, cutoff, safe, cuts, background, paid⟩

/-- The full column estimates at one selected request. -/
theorem layer_overlayColumnBounds_with_precision (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain),
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.sourcePrecision = precision ∧ bounds.joinPrecision = 1 ∧
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  obtain ⟨precision, positive, read⟩ :=
    layer_overlayColumnBounds_atLabels X C hC A word (requestedMainLabels (layerRequestPlan X C hC A word R').working)
  exact ⟨precision, positive, read R' Finset.Subset.rfl⟩

#print axioms layer_overlayColumnBounds_atLabelRates
#print axioms layer_overlayRawBounds_atLabelRates
#print axioms layer_overlayRawBounds_with_precision
#print axioms layer_overlayColumnBounds_with_precision

end Hilbert16.OneRateLayers
