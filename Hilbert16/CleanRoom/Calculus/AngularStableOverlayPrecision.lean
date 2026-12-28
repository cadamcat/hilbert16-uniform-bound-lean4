import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.CleanRoom.Calculus.AngularRawBoundsPrecision
import Hilbert16.CleanRoom.Calculus.AngularStableDefectRate
import Hilbert16.CleanRoom.Calculus.AngularStableSources
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate.ColumnControls
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # The source precision of the stable chart column estimates

The stable chart plan can change its column controls without changing the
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

open private stable_columnRequested_logJetBound stable_columnScaleDomination
  from Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A fixed stable request supplies the raw overlay's source precision. -/
theorem stable_overlayRawBounds_atLabels (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ R' : PacketRequest m n k b,
    requestedMainLabels (stableRequestPlan X C hC A word R').working ⊆ labels → ∀ (O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (_hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1),
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.sourcePrecision = precision ∧ bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      ∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨rate, hrate, readRate⟩ :=
    stable_weightedDefect_rate_of_labels X C hC A word labels
  refine ⟨min rate 1, lt_min hrate one_pos, ?_⟩
  intro R' limited O hO ι T hT hrooms seed E' hE window Hextra hHextra
  let W := (stableRequestPlan X C hC A word R').working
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
  let Q := (stableRequestPlan X C hC A word R₀).working
  have hOtaylor : 1 ≤ O.taylorOrder := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
    exact (stableRequestPlan_taylorOrder X C hC A word R').trans hTaylor
  have hQ : Q = { W with
      taylorOrder := O.taylorOrder
      safeIntervalLength := O.safeIntervalLength
      safeIntervalLength_positive := O.safeIntervalLength_positive
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive
      backstep := O.backstep
      backstep_positive := O.backstep_positive } := by
    simpa only [max_eq_left hOtaylor] using
      stableRequestPlan_columnControls X C hC A word R' O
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
  have hEq : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
      (Tq.test i) ((seed i).weaken hQP) ((E' i).weaken hQP) := by
    intro i
    exact ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hgrowth := stable_eventualGrowth X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq
  have hextra : EventuallyInThreshold Tq (fun _ H =>
      ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons) :=
    ⟨0, Hextra, hHextra, fun _ _ _ h => h⟩
  have hlabelSubset : requestedMainLabels Q ⊆ requestedMainLabels W := by
    rw [hQ] <;> exact Finset.Subset.rfl
  have roomQ : ∀ i, ChartTestRooms (stableChartExtension A) (Tq.test i) := fun i =>
    RequestBoundsRestriction.chartRooms_weaken hQP
      (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO) (hrooms i))
  have defect := readRate R₀ (hlabelSubset.trans limited) Tq (fun i => (seed i).weaken hQP)
    (fun i => (E' i).weaken hQP) roomQ hEq
  have sources := stable_sources_of_defect_with_precision X C hC A word R₀ Tq
    (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) roomQ hEq windowQ hrate defect
  obtain ⟨raw, htr, rawPrecision, hevery, hretained⟩ := exists_rawPacketBounds_planned_with_precision Tq
    (fun i => (E' i).weaken hQP)
    (fun i sign r _ => chartNormalization_stable ((E' i).weaken hQP) sign r)
    (stableRequestPlan X C hC A word R₀).truncation
    (eventually_scale_large Tq)
    (eventuallyInThreshold_mono hgrowth fun _ _ h =>
      ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (stable_eventualTransitions X C hC A word R₀ Tq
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

/-- Specialize the common rate to the working labels of one request. -/
theorem stable_overlayRawBounds_with_precision (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (_hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1),
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.sourcePrecision = precision ∧ bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      ∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨precision, positive, serve⟩ :=
    stable_overlayRawBounds_atLabels X C hC A word (requestedMainLabels (stableRequestPlan X C hC A word R').working)
  exact ⟨precision, positive, serve R' Finset.Subset.rfl⟩

#print axioms stable_overlayRawBounds_atLabels

/-- The differentiated stable column bounds keep both rates on the same overlay. -/
theorem stable_overlayColumnBounds_atLabels (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (labels : Finset (Bool × PacketLabel m)) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ R' : PacketRequest m n k b,
    requestedMainLabels (stableRequestPlan X C hC A word R').working ⊆ labels → ∀ (O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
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
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  obtain ⟨precision, hprecision, mkRaw⟩ := stable_overlayRawBounds_atLabels X C hC A word labels
  refine ⟨precision, hprecision, ?_⟩
  intro R' limited O hO ι T hT hrooms seed E' hE window hdom
  let W := (stableRequestPlan X C hC A word R').working
  let P := W.frameOverlay O
  let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hlarge : O.ordinary.larger ⊆ W.ordinary.larger := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  have hroom : P.ordinary.larger ⊆ (stableChartExtension A).domain :=
    fun _ hz => stableRequestPlan_chart X C hC A word R' (hlarge hz)
  have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (stableChartExtension A).background (complexOrdinaryPart y) l) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := stableRequestPlan_background_bounded X C hC A word R'
    exact ⟨M, fun l w hw x hx => hM l w hw x (hlarge hx)⟩
  obtain ⟨Kr, hKr, Hraw, hHraw, hraw⟩ :=
    stable_columnRequested_logJetBound X C hC A word R' O hO T hrooms E' hdom
  obtain ⟨Hcov, hHcov, coverage⟩ := window
  let Hall : RateThreshold m := ⟨Hraw.comparisons ++ Hcov.comparisons⟩
  have listed : ∀ e ∈ Hall.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 :=
    fun e he => (List.mem_append.mp he).elim (hHraw e) (hHcov e)
  obtain ⟨raw, rawPrecision, hevery, retained, rawTrunc⟩ :=
    mkRaw R' limited O hO ι T hT hrooms seed E' hE ⟨Hcov, hHcov, coverage⟩ Hall listed
  have hretained : ∀ e ∈ Hraw.comparisons, e ∈ raw.threshold.comparisons :=
    fun e he => retained e (List.mem_append_left _ he)
  have cover : ∀ i (z : ℂ), (T'.test i).InWindow raw.threshold z.re →
      (T'.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
    fun i z time => coverage i z ⟨time.1, fun e he => time.2 e (retained e (List.mem_append_right _ he))⟩
  obtain ⟨bounds, transitionTrunc, backgroundTrunc, hsafe, hthreshold, _, hcut, sourceEq, joinEq, _⟩ :=
    exists_chartBounds_of_rawBounds_numerical (stableJet X C hC A word)
    (stableMap_nodes_pos A) T' seed E' hE hroom hjets raw
    cover
    (stableRequestPlan X C hC A word R').backgroundTruncation
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (stableRequestPlan X C hC A word R').backgroundTruncation_terms
  have hscale := fun (hready : ∀ i u,
      bounds.threshold.Ready (T.test i).path u → Hraw.Ready (T.test i).path u) =>
    stable_columnScaleDomination X C hC A word R' O hO T hrooms seed E' hE hdom
      bounds Kr hKr Hraw hready hraw
  have hready : ∀ i u, bounds.threshold.Ready (T.test i).path u →
      Hraw.Ready (T.test i).path u := by
    intro i u hu e he
    rw [hthreshold] at hu
    exact hu e (hretained e he)
  exact ⟨bounds, sourceEq.trans rawPrecision, joinEq, ⟨numericalChartFrameEnteringCosts_of_cutoff T' bounds hcut, hscale hready⟩,
    hcut, hsafe hevery, fun t ht => (transitionTrunc t ht).trans (rawTrunc t ht),
    fun l sign j t ht matchAt => backgroundTrunc l sign j t ht matchAt⟩

/-- Specialize the common rate to the working labels of one request. -/
theorem stable_overlayColumnBounds_with_precision (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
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
      (∀ t ht, (bounds.transition t ht).truncation = sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
  obtain ⟨precision, positive, serve⟩ :=
    stable_overlayColumnBounds_atLabels X C hC A word (requestedMainLabels (stableRequestPlan X C hC A word R').working)
  exact ⟨precision, positive, serve R' Finset.Subset.rfl⟩

#print axioms stable_overlayColumnBounds_atLabels

#print axioms stable_overlayRawBounds_with_precision
#print axioms stable_overlayColumnBounds_with_precision

end Hilbert16.OneRateLayers
