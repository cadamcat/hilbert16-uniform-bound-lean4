import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.LayerListAnswers
import Hilbert16.CleanRoom.Calculus.LayerListLaw
import Hilbert16.CleanRoom.Calculus.LayerPlanLaws
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ColumnControls
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RawPackets.ChartFrameProvenance
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The packet of a layer jet in its chart frame is a primitive leaf

The chart dispersal of a layer jet gives a packet in its chart frame with the core and the plans of the jet
(`ChartDispersal.exists_chartFramePacket_with_core`). The plans read the angles only by keeping them: the plan of a
request at lower angles is its plan read at those angles, since the source plan copies the angles and the fitted room
and the side weight read only the items and the room. The plans have closed demands, name the domains their request
names, keep the items and the list items, read only the data before the ceiling, keep the jet order and raise the Taylor
order to one at most. So the packet has chart plans. On every family of controls which pay a plan, with tests in the
chart rooms, its flag evaluations are covered evaluations, and the column bounds of the layer jet at the frame overlay
of the plan, which is the family itself, have the source truncations, only cutoff sources, their cross control and
every ready column safe. So the packet is a primitive leaf, and a list law
passes to the list with a layer packet appended.
Source: `03-separation.tex:91–112,132–147,149–204,1211–1218`; `04-calculus.tex:34–77,90–158`;
`07-regular.tex:511–641`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {D : RealFlagCoordinates F n b}

/-- The plan of a request at lower angles is its plan read at those angles. -/
theorem layerRequestPlan_lowerAngles (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b) (c : Fin m → ℝ)
    (positive : ∀ j, 0 < c j) :
    (layerRequestPlan X C hC A word (Q.lowerAngles c positive)).working =
      (layerRequestPlan X C hC A word Q).working.lowerAngles c positive :=
  rfl

/-- The plan of a request has closed demands: the source plan of its demands adds no use and no label. -/
theorem layerRequestPlan_closed (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b) :
    ClosedDemands (layerCore X C hC A word) (layerRequestPlan X C hC A word Q).working :=
  have closed := closedDemands_plan (layerCore X C hC A word) Q (layerRequestPlan X C hC A word Q).working.ordinary
  ⟨closed.uses, closed.labels⟩

/-- The plans of requests with the same items and room have the same items and room. -/
theorem layerRequestPlan_sameItems (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) {Q Q' : PacketRequest m n k b}
    (h : Q.SameItems Q') :
    (layerRequestPlan X C hC A word Q).working.SameItems (layerRequestPlan X C hC A word Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, ordinary, named⟩ := h
  dsimp only at labels joins uses transitions normalizations ordinary named
  subst labels joins uses transitions normalizations ordinary named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests with the same list items have the same list items. -/
theorem layerRequestPlan_sameListItems (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) {Q Q' : PacketRequest m n k b}
    (h : Q.SameListItems Q') :
    (layerRequestPlan X C hC A word Q).working.SameListItems (layerRequestPlan X C hC A word Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The laws of chart plans for one family of plans of one core. -/
private theorem chartPlans_of_eq {core : PacketCore (FlagLift F) F n b}
    {plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest core Q} (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (hcore : core = layerCore X C hC A word) (hplan : HEq plan (layerRequestPlan X C hC A word)) :
    (∀ (Q : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j),
      (plan (Q.lowerAngles c positive)).working = (plan Q).working.lowerAngles c positive) ∧
    (∀ Q, ClosedDemands core (plan Q).working) ∧
    (∀ Q, (plan Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements) ∧
    (∀ Q Q' : PacketRequest m n k b, Q.SameItems Q' → (plan Q).working.SameItems (plan Q').working) ∧
    (∀ Q Q' : PacketRequest m n k b, Q.SameListItems Q' → (plan Q).working.SameListItems (plan Q').working) ∧
    (∀ Q Q' : PacketRequest m n k b, Q.SameBeforeCeiling Q' →
      (plan Q).working.SameBeforeCeiling (plan Q').working) ∧
    ∃ jet taylor : ℕ, ∀ Q : PacketRequest m n k b,
      (jet ≤ (plan Q).working.jetOrder ∧ taylor ≤ (plan Q).working.taylorOrder) ∧
      (plan Q).working.jetOrder ≤ max Q.jetOrder jet ∧ (plan Q).working.taylorOrder ≤ max Q.taylorOrder taylor := by
  subst hcore
  obtain rfl := eq_of_heq hplan
  exact ⟨layerRequestPlan_lowerAngles X C hC A word, layerRequestPlan_closed X C hC A word,
    layerRequestPlan_requirements X C hC A word, fun _ _ => layerRequestPlan_sameItems X C hC A word,
    fun _ _ => layerRequestPlan_sameListItems X C hC A word, fun _ _ => layerRequestPlan_before X C hC A word,
    0, 1, fun _ => ⟨⟨Nat.zero_le _, le_max_right _ _⟩, le_max_left _ _, le_rfl⟩⟩

/-- **The packet of a layer jet in its chart frame has chart plans**: its core is the layer core and its plans are the
layer plans. -/
theorem exists_layerChartPlans (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ U : ChartFramePacket A word (layerChartExtension A) (layerDispersal X C hC A word).freeDomain,
      U.core = layerCore X C hC A word ∧ HEq U.data.plan (layerRequestPlan X C hC A word) ∧ ChartPlans U := by
  obtain ⟨U, hcore, hplan, -⟩ := (layerDispersal X C hC A word).exists_chartFramePacket_with_core
  obtain ⟨angles, closed, named, items, listItems, before, floor⟩ := chartPlans_of_eq X C hC A word hcore hplan
  exact ⟨U, hcore, hplan, angles, closed, named, fun h => items _ _ h, fun h => listItems _ _ h,
    fun h => before _ _ h, floor⟩

/-- From flag evaluations of a layer jet on a family covered by one chart threshold, evaluations with the same lifts
which cover the family. -/
theorem exists_layerSeed_of_flag (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) {Q : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Q ι) (flag : ∀ i, PacketFlagEvaluation (layerCore X C hC P word) (T.test i))
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (covered : ∀ i, ChartCovered (layerJet X C hC P word) (T.test i) H)
    (hroom : Q.ordinary.larger ⊆ (layerChartExtension P).domain) :
    ∃ seed : ∀ i, PacketEvaluation (layerCore X C hC P word) (T.test i), (∀ i, (seed i).lift = (flag i).lift) ∧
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
    PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually (layerJet X C hC P word) (layerMap_nodes_pos P)
      (T.test i) (flag i) (fun sign => (flag i).lift sign ⟨0, layerMap_nodes_pos P⟩) H (covered i) (ready i) hroom
      (layerJet_raw_domain_retag X C hC P word)
  refine ⟨fun i => (flag i).extend (raw i), fun _ => rfl, H, expr, ?_⟩
  intro i z window
  apply PacketEvaluation.coverAtOfWindow
  change (T.test i).InWindow (raw i).coverageThreshold z.re
  rw [hbound i]
  exact window

set_option maxHeartbeats 1600000 in
/-- **Bounds of a layer jet at the demands of a plan** on every family of controls which pay the plan, with tests in
the chart rooms, for flag evaluations: evaluations with their lifts and the backgrounds of the frame, and bounds with
the source truncations, only cutoff sources, their cross control and every ready column after the path start safe.
The family weakened to the frame overlay of the plan on the request is the family itself.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`. -/
theorem layer_plannedBounds (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Rq O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC P word Rq).working.Refines (O.withItems (layerRequestPlan X C hC P word Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (layerChartExtension P)
      ((A.withItems (layerRequestPlan X C hC P word Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation (layerCore X C hC P word)
      ((A.withItems (layerRequestPlan X C hC P word Rq).working).test i)) :
    ∃ (Ev : ∀ i, PacketEvaluation (layerCore X C hC P word)
        ((A.withItems (layerRequestPlan X C hC P word Rq).working).test i))
      (Db : DifferentiatedPacketBounds (A.withItems (layerRequestPlan X C hC P word Rq).working) Ev),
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
  let W := (layerRequestPlan X C hC P word Rq).working
  let Ow := O.withItems W
  let T := A.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation (layerCore X C hC P word) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation (layerCore X C hC P word) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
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
    obtain ⟨bounds, hcross, hcut, hevery, truncations, backgrounds⟩ := layer_overlayColumnBounds_planned X C hC P word Rq Ow hO ι T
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

/-- The layer jet has the named bounds at its chart frame, core and plans. -/
theorem layer_plannedBoundsPremise (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (hE : FlagChartRegular (layerChartExtension P)) :
    PlannedBoundsAll (layerChartExtension P) hE (layerCore X C hC P word) (layerRequestPlan X C hC P word) := by
  intro Rq O refines ι A _ rooms seed
  obtain ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    layer_plannedBounds X C hC P word Rq O refines A rooms seed
  exact ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, fun i u after ready =>
    safe i u (((A.test i).path_backstep.trans_eq (A.test i).geometry_backstep.symm).trans_lt after) ready⟩

/-- **The packet of a layer jet in its chart frame is a primitive leaf**: its core is the layer core, and it has chart
plans and the named bounds. -/
theorem exists_layerChartLeaf (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ U : ChartFramePacket P word (layerChartExtension P) (layerDispersal X C hC P word).freeDomain,
      U.core = layerCore X C hC P word ∧ ChartPlans U ∧ PlannedChartBounds U := by
  obtain ⟨U, hcore, hplan, plans⟩ := exists_layerChartPlans X C hC P word
  have transport : ∀ (core : PacketCore (FlagLift F) F n b) (plan : ∀ Q : PacketRequest m n k b,
      PlannedPacketRequest core Q), core = layerCore X C hC P word → HEq plan (layerRequestPlan X C hC P word) →
      PlannedBoundsAll (layerChartExtension P) U.regular core plan := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    exact layer_plannedBoundsPremise X C hC P word U.regular
  exact ⟨U, hcore, plans, transport U.core U.data.plan hcore hplan⟩

/-- A raw function equal to one with identity tags, and domains and values free of the representative, takes every
tag on the domain and the values of each representative. -/
private theorem marks_of_eq {d : ℕ} {g g' : LiftedFunction (FlagLift F) d} (e : g = g')
    (r : g.Representative) (t : FlagLift F)
    (hdom : ∀ r s : g'.Representative, g'.domain r = g'.domain s := by intro _ _; rfl)
    (hval : ∀ r s : g'.Representative, g'.value r = g'.value s := by intro _ _; rfl)
    (hsurj : ∀ t : FlagLift F, ∃ s : g'.Representative, g'.tag s = t := by intro t; exact ⟨t, rfl⟩) :
    ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r := by
  cases e
  obtain ⟨s, hs⟩ := hsurj t
  exact ⟨s, hs, hdom s r, hval s r⟩

/-- The terminal marks of a layer jet are free: its leaf raws are the central function, zero or holomorphic
coefficients, with identity tags and one domain and one value. -/
theorem layerCore_terminalMarksFree (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    TerminalMarksFree (layerCore X C hC P word).toPacketAtlas := by
  classical
  intro sign ν r t
  have raw : (layerJet X C hC P word).raw sign (PacketLabel.leaf m ν) =
      layerRaw Φ (layerChartData P) word (layerTree X C P word)
        (layerPrefixRaw X C hC P word (layerChartExtension P) (layerChartData P)
          (layerPrefixSmooth_chartData X C word P)) sign (PacketLabel.leaf m ν) := rfl
  by_cases h0 : (PacketLabel.leaf m ν).1 = 0
  · exact marks_of_eq (raw.trans (by unfold layerRaw; exact if_pos h0)) r t
  · by_cases ha : labelAbsent (layerTree X C P word) sign (PacketLabel.leaf m ν)
    · exact marks_of_eq (raw.trans (by unfold layerRaw; exact (if_neg h0).trans (if_pos ha))) r t
    · exact marks_of_eq (raw.trans (by unfold layerRaw; exact (if_neg h0).trans ((if_neg ha).trans (dif_pos rfl)))) r t

/-- The terminal marks of the background packets of a layer jet are free: they are the chart backgrounds, with
identity tags and one domain and one value. -/
theorem layerCore_backgroundMarksFree (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (l : Fin m) :
    TerminalMarksFree ((layerCore X C hC P word).backgroundAtlas l) :=
  fun _ _ _ t => ⟨t, rfl, rfl, rfl⟩

/-- The tree of a layer jet is pruned at its zero prefixes: its children are those of the exponents of its support,
and an exponent which has a child after a zero prefix has the zero child at every shorter zero prefix. -/
theorem layerCore_zeroPrefixPruned (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) : ZeroPrefixPruned (layerCore X C hC P word) := by
  intro sign j c child i
  obtain ⟨ν, support, zeroPrefix, -⟩ := child
  exact ⟨ν, support, funext fun l => congrFun zeroPrefix ⟨l.val, lt_trans l.isLt i.isLt⟩, congrFun zeroPrefix i⟩

/-- A core whose primitive lift is injective is coherent at every order for every family of plans: two evaluations
with the same lift read one representative. -/
theorem packetCoherence_of_injective_lift_at {Tag : Type} (core : PacketCore Tag F n b)
    (injective : Function.Injective core.primitiveLift) (order : ℕ)
    (plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest core Q) : PacketCoherence core order plan := by
  refine ⟨fun R R' ι ι' A A' E E' _ _ => ?_, fun R R' ι ι' A A' E E' _ _ => ?_⟩
  · refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
      fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
    have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := injective hlift
    have hinput : (A.test i).input z = (A'.test i').input z := by
      simp only [PacketTest.input, hjet.1, hjet.2.1]
    revert r'
    rw [← htag, ← hinput]
    intro r'
    exact Filter.eventuallyEq_of_mem
      (((a.function.domain_open r.representative).inter
        (a.function.domain_open r'.representative)).mem_nhds ⟨r.contains, r'.contains⟩)
      (a.function.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm))
  · refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
      fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
    have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := injective hlift
    have hinput : (A.test i).input z = (A'.test i').input z := by
      simp only [PacketTest.input, hjet.1, hjet.2.1]
    revert r'
    rw [← htag, ← hinput]
    intro r'
    exact Filter.eventuallyEq_of_mem
      (((a.function.domain_open r.representative).inter
        (a.function.domain_open r'.representative)).mem_nhds ⟨r.contains, r'.contains⟩)
      (a.function.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm))

/-- **A list law passes to the list with a layer packet appended**: for a frame atom of the frame whose core is the
layer core, with its reads and its real room in that of the frame. The packet of the layer jet in
its chart frame is the leaf, its terminal marks are free, its tree is pruned at its zero prefixes, and the layer core is
coherent at every order.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–432`;
`07-regular.tex:511–641`. -/
theorem ListedLaw.appendLayer {Kf : PacketCore (FlagLift F) F n b} {v : ℕ} {Y : Fin v → FrameAtom Kf}
    (law : ListedLaw Kf Y) (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Z : FrameAtom Kf)
    (hZ : Z.core = layerCore X C hC P word)
    (reads : ∀ W : ServedChart Kf, ReadsAtMarks W.carrier W.mark Z.core)
    (inside : Z.core.realDomain ⊆ Kf.realDomain) :
    ListedLaw Kf (Fin.snoc (α := fun _ => FrameAtom Kf) Y Z) := by
  obtain ⟨U, hU, plans, bounds⟩ := exists_layerChartLeaf X C hC P word
  have injective : Function.Injective Z.core.primitiveLift := by
    rw [hZ]
    exact fun _ _ h => h
  have marks : TerminalMarksFree Z.core.toPacketAtlas := by
    rw [hZ]
    exact layerCore_terminalMarksFree X C hC P word
  have pruned : ZeroPrefixPruned Z.core := by
    rw [hZ]
    exact layerCore_zeroPrefixPruned X C hC P word
  exact law.appendChart U plans bounds Z (hZ.trans hU.symm) marks reads
    (packetCoherence_of_injective_lift_at Z.core injective) inside pruned

#print axioms layerRequestPlan_lowerAngles
#print axioms layerRequestPlan_closed
#print axioms layerRequestPlan_sameItems
#print axioms layerRequestPlan_sameListItems
#print axioms exists_layerChartPlans
#print axioms exists_layerSeed_of_flag
#print axioms layer_plannedBounds
#print axioms layer_plannedBoundsPremise
#print axioms exists_layerChartLeaf
#print axioms layerCore_terminalMarksFree
#print axioms layerCore_backgroundMarksFree
#print axioms layerCore_zeroPrefixPruned
#print axioms packetCoherence_of_injective_lift_at
#print axioms ListedLaw.appendLayer

end Hilbert16.CleanRoom.JointGrowth
