import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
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
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.StableChartPlans
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.RawBoundsTransport
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate.ColumnControls
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.RequestRooms.AngularRooms
/-! # The packet of a one-rate stable jet as a primitive leaf

The column bounds of a stable jet on the frame overlay of a stable plan keep the truncations of the plan: the raw
bounds transported back keep their transition truncations, and the differentiated bounds read from them keep the
source truncations of the transitions and of the background transitions. On every family of controls which pay a plan,
at the demands of the plan, with tests in the chart rooms, every flag evaluation then has an evaluation with its lifts
and the backgrounds of the frame, and bounds with the source truncations, only cutoff sources, their cross control and
every ready column after the common start safe. With the plan laws, the packet of the stable jet in its chart frame is
a primitive leaf.
Source: `07-regular.tex:433–641`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:34–77,90–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

open private stable_columnRequested_logJetBound stable_columnScaleDomination from
  Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate

variable {S : StableSpec} {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
  {a : ℕ} {K : ScalarKernel a} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Raw bounds on the frame overlay of a stable plan, keeping the truncations of the plan on the transitions. -/
private theorem stable_overlayRawBounds_truncated (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (stableRequestPlan X C hC A word R').working.Refines O)
    (ι : Type) (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Hextra : RateThreshold m)
    (hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) :
    ∃ bounds : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      bounds.EveryColumn ∧ (∀ e ∈ Hextra.comparisons, e ∈ bounds.threshold.comparisons) ∧
      ∀ t ht, (bounds.transition t ht).truncation =
        sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget := by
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
  obtain ⟨raw, htr, hevery, hretained⟩ := exists_rawPacketBounds_planned Tq
    (fun i => (E' i).weaken hQP)
    (fun i sign r _ => chartNormalization_stable ((E' i).weaken hQP) sign r)
    (stableRequestPlan X C hC A word R₀).truncation
    (eventually_scale_large Tq)
    (eventuallyInThreshold_mono hgrowth fun _ _ h =>
      ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (stable_eventualTransitions X C hC A word R₀ Tq
      (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT hEq windowQ)
    (stable_eventualSources X C hC A word R₀ Tq
      (fun i => (seed i).weaken hQP) (fun i => (E' i).weaken hQP) hT
      (fun i => RequestBoundsRestriction.chartRooms_weaken hQP
        (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO) ( hrooms i))) hEq windowQ)
    _ (eventuallyInThreshold_and Tq
      (eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2) hextra)
  have hlabels : Q.labels = P.labels := by rw [hQ]; rfl
  have hwords : Q.derivatives = P.derivatives := by rw [hQ]; rfl
  have htransitions : Q.transitions = P.transitions := by rw [hQ]; rfl
  have hnormalizations : Q.normalizations = P.normalizations := by rw [hQ]; rfl
  have hinterval : Q.safeIntervalLength = P.safeIntervalLength := by rw [hQ]; rfl
  have hcollar : Q.collarWindowConstant = P.collarWindowConstant := by rw [hQ]; rfl
  have hback : Q.backstep = P.backstep := by rw [hQ]; rfl
  obtain ⟨bounds, _, hthreshold, hbounds, htrunc⟩ := rawPacketBounds_unweaken_truncation hQP htaylor hlabels hwords
    htransitions hnormalizations hinterval hcollar hback
      (by rw [hQ]; rfl) T' E' raw
  exact ⟨bounds, hbounds hevery, by simpa only [hthreshold] using hretained,
    fun t ht => (htrunc t ht).trans (htr t _)⟩

/-- Differentiated overlay bounds of a stable plan from raw bounds which keep the truncations of the plan. -/
private theorem stable_overlayColumnBounds_of_raw_truncated (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (stableRequestPlan X C hC A word R').working.Refines O)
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
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (mkRaw : ∀ (H : RateThreshold m),
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) →
      ∃ raw : RawPacketBounds (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
        raw.EveryColumn ∧ (∀ e ∈ H.comparisons, e ∈ raw.threshold.comparisons) ∧
        ∀ t ht, (raw.transition t ht).truncation =
          sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) :
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation =
        sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget := by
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
  obtain ⟨raw, hevery, retained, rawTrunc⟩ := mkRaw Hall listed
  have hretained : ∀ e ∈ Hraw.comparisons, e ∈ raw.threshold.comparisons :=
    fun e he => retained e (List.mem_append_left _ he)
  have cover : ∀ i (z : ℂ), (T'.test i).InWindow raw.threshold z.re →
      (T'.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
    fun i z time => coverage i z ⟨time.1, fun e he => time.2 e (retained e (List.mem_append_right _ he))⟩
  obtain ⟨bounds, transitionTrunc, backgroundTrunc, hsafe, hthreshold, _hnorm, hcut⟩ :=
    exists_chartBounds_of_rawBounds_provenance (stableJet X C hC A word)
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
  exact ⟨bounds, ⟨numericalChartFrameEnteringCosts_of_cutoff T' bounds hcut, hscale hready⟩,
    hcut, hsafe hevery, fun t ht => (transitionTrunc t ht).trans (rawTrunc t ht),
    fun l sign j t ht matchAt => backgroundTrunc l sign j t ht matchAt⟩

/-- **Planned column bounds of the stable jet** on the frame overlay of a stable plan on every request it refines:
bounds with their cross control, only cutoff sources, every ready column after the path start safe, and the source
truncations of the plan on the transitions and on the background transitions.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`. -/
theorem stable_overlayColumnBounds_planned (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' O : PacketRequest m n k b) (hO : (stableRequestPlan X C hC A word R').working.Refines O)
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
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ bounds : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      NumericalChartFrameCrossControl (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) bounds ∧
      (∀ s : PacketSourceIndex bounds.toUniformPacketBounds,
        s.term.mechanism.joinIndex = none) ∧
      (∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) bounds.threshold bounds.constant u) ∧
      (∀ t ht, (bounds.transition t ht).truncation =
        sourcePrefixTruncation (stableCore X C hC A word).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget :=
  stable_overlayColumnBounds_of_raw_truncated X C hC A word R' O hO ι T hT hrooms seed E' hE window hdom
    (fun H hH => stable_overlayRawBounds_truncated X C hC A word R' O hO ι T hT hrooms seed E' hE window H hH)

/-- From flag evaluations of a stable jet on a family covered by one chart threshold, evaluations with the same lifts
which cover the family. -/
theorem exists_stableSeed_of_flag (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) {Q : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Q ι) (flag : ∀ i, PacketFlagEvaluation (stableCore X C hC P word) (T.test i))
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (covered : ∀ i, ChartCovered (stableJet X C hC P word) (T.test i) H)
    (hroom : Q.ordinary.larger ⊆ (stableChartExtension P).domain) :
    ∃ seed : ∀ i, PacketEvaluation (stableCore X C hC P word) (T.test i), (∀ i, (seed i).lift = (flag i).lift) ∧
      PacketFamilyCoverage T seed := by
  have expr : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases hH e he with ⟨j, hj⟩ | ⟨j, l, hjl, hgap⟩
    · obtain ⟨t, ht, eq⟩ := T.logarithm_comparisons j
      exact ⟨t, ht, hj.trans eq.symm⟩
    · obtain ⟨t, ht, eq⟩ := T.gap_comparisons j l hjl
      exact ⟨t, ht, hgap.trans eq.symm⟩
  have ready (i : ι) : ∀ᶠ u in Filter.atTop, H.Ready (T.test i).path u := by
    obtain ⟨s, _, hs, _⟩ := PlannedFrom.coverage_cut (T.test i) H hH
    exact (Filter.eventually_gt_atTop s).mono hs
  choose raw _ hbound _ using fun i =>
    PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually (stableJet X C hC P word) (stableMap_nodes_pos P)
      (T.test i) (flag i) (fun sign => (flag i).lift sign ⟨0, stableMap_nodes_pos P⟩) H (covered i) (ready i) hroom
      (stableJet_raw_domain_retag X C hC P word)
  refine ⟨fun i => (flag i).extend (raw i), fun _ => rfl, H, expr, ?_⟩
  intro i z window
  apply PacketEvaluation.coverAtOfWindow
  change (T.test i).InWindow (raw i).coverageThreshold z.re
  rw [hbound i]
  exact window

set_option maxHeartbeats 1600000 in
/-- **Bounds of a stable jet at the demands of a plan** on every family of controls which pay the plan, with tests in
the chart rooms, for flag evaluations: evaluations with their lifts and the backgrounds of the frame, and bounds with
the source truncations, only cutoff sources, their cross control and every ready column after the path start safe.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`. -/
theorem stable_plannedBounds (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (Rq O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC P word Rq).working.Refines (O.withItems (stableRequestPlan X C hC P word Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (stableChartExtension P)
      ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation (stableCore X C hC P word)
      ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i)) :
    ∃ (Ev : ∀ i, PacketEvaluation (stableCore X C hC P word)
        ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i))
      (Db : DifferentiatedPacketBounds (A.withItems (stableRequestPlan X C hC P word Rq).working) Ev),
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation (stableChartExtension P) (flagChartRegular (stableChartExtension P)) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation (stableCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (stableRequestPlan X C hC P word Rq).working) Db ∧
      ∀ i u, (A.test i).path.start < u → Db.threshold.Ready (A.test i).path u →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  let W := (stableRequestPlan X C hC P word Rq).working
  let Ow := O.withItems W
  let T := A.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation (stableCore X C hC P word) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation (stableCore X C hC P word) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
        (∀ i, (Ev i).lift = (flag' i).lift) ∧
        (∀ i, ChartFrameBackgroundEvaluation (stableChartExtension P) (flagChartRegular (stableChartExtension P))
          (Ev i)) ∧
        (∀ t ht, (Db.transition t ht).truncation =
          sourcePrefixTruncation (stableCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((stableCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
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
    let Q := (stableRequestPlan X C hC P word R₀).working
    have hOtaylor : 1 ≤ Ow.taylorOrder := by
      rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
      exact (stableRequestPlan_taylorOrder X C hC P word Rq).trans hTaylor
    have hQ : Q = { W with
        taylorOrder := Ow.taylorOrder
        backstep := Ow.backstep
        backstep_positive := Ow.backstep_positive
        safeIntervalLength := Ow.safeIntervalLength
        safeIntervalLength_positive := Ow.safeIntervalLength_positive
        collarWindowConstant := Ow.collarWindowConstant
        collarWindowConstant_positive := Ow.collarWindowConstant_positive } := by
      simpa only [max_eq_left hOtaylor] using stableRequestPlan_columnControls X C hC P word Rq Ow
    have hQP : Q.Refines (W.frameOverlay Ow) := by
      rw [hQ]
      rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, hback, hsmall, hlarge⟩
      exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
        fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
    have htaylor : Q.taylorOrder = (W.frameOverlay Ow).taylorOrder := by rw [hQ]; rfl
    let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    let Tq := T'.weaken hQP htaylor
    have hlarge : Ow.ordinary.larger ⊆ W.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hroom : (W.frameOverlay Ow).ordinary.larger ⊆ (stableChartExtension P).domain :=
      fun _ hz => stableRequestPlan_chart X C hC P word Rq (hlarge hz)
    obtain ⟨H, expr, raw⟩ := stableJet_coverage X C hC P word R₀ Tq.commonBound
      (max Tq.bufferBound Tq.polylogBound) Tq.geometry_error
    have hc : ∀ i, ChartCovered (stableJet X C hC P word) (T'.test i) H :=
      fun i => RequestBoundsRestriction.chartRawCovered_unweaken (T'.test i) hQP
        (by rw [hQ]; rfl) (by rw [hQ]; rfl) (by rw [hQ]; rfl)
        (raw (Tq.test i).errorFromStart
          (RequestBoundsRestriction.chartRooms_weaken hQP
            (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
              (rooms i))) (Tq.geometry_bound i)
          ((Tq.buffer_bound i).trans (le_max_left _ _))
          ((Tq.polylog_bound i).trans (le_max_right _ _)) (Tq.errorFromStart_error_le i))
    obtain ⟨whole, lift, hwhole⟩ := exists_stableSeed_of_flag X C hC P word T' flag' H expr hc hroom
    choose seed hseedLift _terminal preserve hseedDom using
      fun i => (whole i).exists_raw_domains_in_retained_rooms_window
    have window : PacketFamilyCoverage T' seed := by
      obtain ⟨H₀, listed, cover⟩ := hwhole
      exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
    choose E' hE _terminal' using fun i => exists_chartReevaluation_with_terminalLift
      (stableJet X C hC P word) (stableMap_nodes_pos P) (T'.test i) (seed i)
      (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    have covers : T.Covers (stableRequestPlan X C hC P word Rq).comparisons := by
      intro e he
      change e ∈ ([] : List (RateExpression m)) at he
      simp at he
    obtain ⟨bounds, hcross, hcut, hevery, truncations, backgrounds⟩ := stable_overlayColumnBounds_planned X C hC P word Rq Ow hO ι T
      covers rooms seed E' hE window (by
        intro i sign α z hz
        rw [(hE i).domain] at hz
        obtain ⟨s, j, hj, hz⟩ := hseedDom i sign α z hz
        exact ⟨s, j, hj, (T.test i).weaken_domain_subset
          (PacketRequest.frameOverlay_refines_right hO) hz⟩)
    exact ⟨E', bounds, fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((T'.test i).room_ordinary_range hz).1,
        hroom ((T'.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      truncations, backgrounds, hcut, hcross, hevery⟩
  exact main T (T.weaken_self _).symm flag

/-- The stable jet has the named bounds at its chart frame, core and plans. -/
theorem stable_plannedBoundsPremise (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (hE : FlagChartRegular (stableChartExtension P)) :
    PlannedBoundsAll (stableChartExtension P) hE (stableCore X C hC P word) (stableRequestPlan X C hC P word) := by
  intro Rq O refines ι A _ rooms seed
  obtain ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    stable_plannedBounds X C hC P word Rq O refines A rooms seed
  exact ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, fun i u after ready =>
    safe i u (((A.test i).path_backstep.trans_eq (A.test i).geometry_backstep.symm).trans_lt after) ready⟩

/-- **The stable chart dispersal is a primitive leaf in its own chart frame**: its core and plans have the laws of chart
plans and the named bounds. -/
theorem stable_dispersalLeaf (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    DispersalLeaf (stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)) :=
  ⟨stablePlan_laws X C hC A word, stable_plannedBoundsPremise X C hC A word (flagChartRegular _)⟩

/-- **The packet of a stable jet in its chart frame is a primitive leaf**: its core is the stable core, and it has
chart plans and the named bounds. -/
theorem exists_stableChartLeaf (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∃ U : ChartFramePacket A word (stableChartExtension A)
        (stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)).freeDomain,
      U.core = stableCore X C hC A word ∧ ChartPlans U ∧ PlannedChartBounds U := by
  obtain ⟨U, hcore, -, -, -, -, plans, bounds⟩ := (stable_dispersalLeaf X C hC A word).exists_chartLeaf
  exact ⟨U, hcore, plans, bounds⟩

#print axioms stable_overlayColumnBounds_planned
#print axioms exists_stableSeed_of_flag
#print axioms stable_plannedBounds
#print axioms stable_plannedBoundsPremise
#print axioms stable_dispersalLeaf
#print axioms exists_stableChartLeaf

end Hilbert16.CleanRoom.JointGrowth
