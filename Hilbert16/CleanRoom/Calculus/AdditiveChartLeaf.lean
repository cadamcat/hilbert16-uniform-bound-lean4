import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.ChargeAbsentRoomGrowth
import Hilbert16.AdditiveA.Pending.ChargePlanBackground
import Hilbert16.AdditiveA.Pending.ChargeRootRoomGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OverlayPlan
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RawBoundsWithThreshold
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RestrictRawRooms
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SourcesAtPlan
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TransitionsAtPlan
import Hilbert16.AdditiveA.Pending.PrefixCoverage
import Hilbert16.AdditiveA.Pending.PrefixRawRetag
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.AdditiveChartPlans
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RequestRooms.AngularRooms
/-! # The packet of additive charge data as a primitive leaf

The plans of additive charge data on their explicit prefix data truncate every transition at its source prefix. The
column bounds on the frame overlay of such a plan keep these truncations: the raw bounds keep the truncations of the
plan on the transitions, and the differentiated bounds read from them keep them and the background truncations of the
plan. On every family of controls which pay a plan, at the demands of the plan, with tests in the chart rooms, every
flag evaluation then has an evaluation with its lifts and the backgrounds of the frame, and bounds with the source
truncations, only cutoff sources, their cross control and every ready column after the common start safe. With the
plan laws, the packet of the canonical additive chart dispersal, whose prefix data are the explicit ones, in its chart
frame is a primitive leaf.
Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:34–77,90–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.AdditiveA

open private additivePrefix_overlayScaleDomination from Hilbert16.AdditiveA.Pending.PrefixColumnStructure

open private additivePrefix_presentRoomGrowth_withThreshold additivePrefix_rootCover_withThreshold from
  Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RawBoundsWithThreshold

/-- Two truncations of one prefix with the same cutoff are equal: the terms are the children below the cutoff. -/
theorem prefixTruncation_eq_of_cutoff {m n : ℕ} {b : Space n} {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} (P Q : PrefixTruncation T sign j α M) (h : P.cutoff = Q.cutoff) : P = Q := by
  obtain ⟨c, d, t, e⟩ := P
  obtain ⟨c', d', t', e'⟩ := Q
  dsimp only at h
  subst h
  have terms : t = t' := Finset.ext fun a => (e a).trans (e' a).symm
  subst terms
  rfl

/-- The source truncation of the additive plans is the source truncation of a prefix. -/
theorem additive_sourcePrefixTruncation_local {m n : ℕ} {b : Space n} (T : PacketTree m n b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    sourcePrefixTruncation_local T sign j α M = sourcePrefixTruncation T sign j α M :=
  prefixTruncation_eq_of_cutoff _ _ rfl

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- Raw bounds of an additive jet on its explicit prefix data on every controlled family of a plan, with every column,
the comparisons of a given threshold, the coverage window, and the source truncations of the plan on the
transitions. -/
theorem additive_columnRawBounds_truncated (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R S : PacketRequest m n k b)
    (hS : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working = S)
    {ι : Type} (T : ControlledPacketTests F b S ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (Hextra : RateThreshold m)
    (hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) :
    ∃ B : RawPacketBounds T E', (∀ t ht, (B.transition t ht).truncation =
        sourcePrefixTruncation ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)).tree t.sign t.band t.prefixValues t.budget) ∧ B.EveryColumn ∧
      (∀ e ∈ Hextra.comparisons, e ∈ B.threshold.comparisons) ∧
      ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z := by
  subst hS
  have hgrowth := eventualGrowth_of_roomGrowth T E'
    (rawRoomGrowth_of_cover T E'
      (additive_rootRoomGrowth hmodel X G word (additivePrefixData_mk hmodel X G word) R T seed E' hE)
      (additivePrefix_presentRoomGrowth_withThreshold hmodel X G word R T seed E' hT hrooms hE)
      (additive_absentRoomGrowth hmodel X G word (additivePrefixData_mk hmodel X G word) R T seed E' hE)
      (additivePrefix_rootCover_withThreshold X G word (additivePrefixData_mk hmodel X G word)))
  have hEvery : EventuallyInThreshold T fun K H =>
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E' i) H K u :=
    eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2
  have hextra : EventuallyInThreshold T fun _ H => ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons :=
    ⟨0, Hextra, hHextra, fun _ _ _ hH => hH⟩
  obtain ⟨B, htr, hEv, hEx⟩ := exists_rawPacketBounds_planned T E'
    (fun i sign r _ => chartNormalization (E' i) sign r)
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).truncation
    (eventually_scale_large T)
    (eventuallyInThreshold_mono hgrowth fun _ _ h => ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (additivePrefix_columnTransitions hmodel X G word R T seed E' hT hrooms hE window)
    (additivePrefix_columnSources hmodel X G word R T seed E' hT hrooms hE window)
    _ (eventuallyInThreshold_and T hEvery (eventuallyInThreshold_and T hextra window.event))
  exact ⟨B, fun t ht => (htr t ht).trans (additive_sourcePrefixTruncation_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)).tree t.sign t.band t.prefixValues t.budget), hEv, hEx⟩

/-- From flag evaluations of an additive jet on its explicit prefix data, on a family covered by one chart threshold,
evaluations with the same lifts which cover the family. -/
theorem exists_additiveSeed_of_flag (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) {Q : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b Q ι)
    (flag : ∀ i, PacketFlagEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) (T.test i))
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (covered : ∀ i, ChartCovered (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (T.test i) H)
    (hroom : Q.ordinary.larger ⊆ (additiveChartExtension G).domain) :
    ∃ seed : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) (T.test i),
      (∀ i, (seed i).lift = (flag i).lift) ∧ PacketFamilyCoverage T seed := by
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
    PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)) (additiveMap_nodes_pos hmodel G)
      (T.test i) (flag i) (fun sign => (flag i).lift sign ⟨0, additiveMap_nodes_pos hmodel G⟩) H (covered i)
      (ready i) hroom (additivePrefix_raw_domain_retag hmodel X G word)
  refine ⟨fun i => (flag i).extend (raw i), fun _ => rfl, H, expr, ?_⟩
  intro i z window
  apply PacketEvaluation.coverAtOfWindow
  change (T.test i).InWindow (raw i).coverageThreshold z.re
  rw [hbound i]
  exact window

set_option maxHeartbeats 1600000 in
/-- **Bounds of an additive jet on its explicit prefix data at the demands of a plan** on every family of controls
which pay the plan, with tests in the chart rooms, for flag evaluations: evaluations with their lifts and the
backgrounds of the frame, and bounds with the source truncations, only cutoff sources, their cross control and every
ready column after the path start safe.
Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112,149–204`; `04-calculus.tex:90–158`. -/
theorem additive_plannedBounds (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (Rq O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working.Refines
      (O.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (additiveChartExtension G)
      ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i)) :
    ∃ (Ev : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G))
        ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i))
      (Db : DifferentiatedPacketBounds
        (A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working) Ev),
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation (additiveChartExtension G)
        (flagChartRegular (additiveChartExtension G)) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl
        (A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working) Db ∧
      ∀ i u, (A.test i).path.start < u → Db.threshold.Ready (A.test i).path u →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  classical
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let hm := additiveMap_nodes_pos hmodel G
  let W := (additivePrefixPlan hmodel X G word pd Rq).working
  let Ow := O.withItems W
  let T := A.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation (J.toCore hm) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation (J.toCore hm) (T'.test i)) (Db : DifferentiatedPacketBounds T' Ev),
        (∀ i, (Ev i).lift = (flag' i).lift) ∧
        (∀ i, ChartFrameBackgroundEvaluation (additiveChartExtension G)
          (flagChartRegular (additiveChartExtension G)) (Ev i)) ∧
        (∀ t ht, (Db.transition t ht).truncation =
          sourcePrefixTruncation (J.toCore hm).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 t.budget) ∧
        (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        NumericalChartFrameCrossControl T' Db ∧
        ∀ i u, (T'.test i).path.start < u → Db.threshold.Ready (T'.test i).path u →
          SafeColumn (Ev i) Db.threshold Db.constant u := by
    rintro T' rfl flag'
    let P := W.frameOverlay Ow
    let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    have hroom : P.ordinary.larger ⊆ (additiveChartExtension G).domain := by
      exact fun x hx => additiveRequestPlan_chart hmodel X G word (additiveChartData G) pd Rq
        (hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)
    have hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
        complexOrdinaryPart x ∈ P.ordinary.larger →
          ‖complexIndependentJet w
            (fun y => (additiveChartExtension G).background (complexOrdinaryPart y) l) x‖ ≤ M := by
      obtain ⟨M, hM⟩ := additivePrefixPlan_background_bounded hmodel X G word pd Rq
      exact ⟨M, fun l w hw x hx => hM l w hw x (hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)⟩
    have hcut : ∀ c r, (J.cutoff c).domain r =
        {x | complexOrdinaryPart x ∈ (additiveChartExtension G).domain} := by
      intros
      rfl
    have hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t := by
      exact fun c t => ⟨t, rfl⟩
    have hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s := by
      intros
      rfl
    have hp : (additivePrefixPlan hmodel X G word pd (Rq.frameOverlay Ow)).working = P :=
      additivePrefixPlan_frameOverlay hmodel X G word Rq Ow hO
    obtain ⟨H, expr, raw⟩ := additivePrefix_coverage hmodel X G word (Rq.frameOverlay Ow)
      Tf.commonBound (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
    have hc : ∀ i, ChartCovered J (Tf.test i) H := by
      have h : ∀ U : PacketTest F n b P, ChartTestRooms (additiveChartExtension G) U →
          U.geometry.constant ≤ Tf.commonBound →
          U.geometry.bufferPower ≤ max Tf.bufferBound Tf.polylogBound →
          U.geometry.polylogPower ≤ max Tf.bufferBound Tf.polylogBound →
          (∀ u, U.geometry.error.value u ≤ Tf.geometry_error.value u) → ChartCovered J U H := by
        rw [← hp]
        exact raw
      exact fun i => h (Tf.test i).errorFromStart
        (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
          (rooms i)) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)
    obtain ⟨whole, lift, hwhole⟩ := exists_additiveSeed_of_flag hmodel X G word Tf flag' H expr hc hroom
    choose Ev₀ hEv₀lift _bg _terminal preserve hEv₀rooms using fun i =>
      exists_evaluation_rawDomains_in_rooms_covered (whole i)
    have window : PacketFamilyCoverage Tf Ev₀ := by
      obtain ⟨H₀, listed, cover⟩ := hwhole
      exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
    choose Ev' hE _terminal' using fun i =>
      exists_chartReevaluation_with_terminalLift J hm (Tf.test i) (Ev₀ i)
        (fun c r => (hcut c r).symm.subset) hrep hval
    have hrawRooms : ∀ i sign (j : Fin m) (α : Space j.val),
        (Ev' i).domain sign ⟨j.castSucc, α⟩ ⊆ ((Tf.test i).geometry.room sign j).domain := by
      intro i sign j α
      rw [(hE i).domain]
      exact hEv₀rooms i sign j α
    obtain ⟨Hextra, hHextra, hscale⟩ :=
      additivePrefix_overlayScaleDomination hmodel X G word Rq Ow hO T Ev₀ Ev' hE rooms hrawRooms
    obtain ⟨B, htrB, hB, hBextra, covered⟩ :=
      additive_columnRawBounds_truncated hmodel X G word (Rq.frameOverlay Ow) P hp Tf Ev₀ Ev'
        (by intro e he; change e ∈ ([] : List (RateExpression m)) at he; simp at he)
        (fun i => RequestBoundsRestriction.chartRooms_weaken
          (PacketRequest.frameOverlay_refines_right hO) (rooms i)) hE window Hextra hHextra
    obtain ⟨Db, htrD, hbtD, hsafe, hDb_threshold, _hDb_normalization, hcut_sources⟩ :=
      exists_chartBounds_of_rawBounds_provenance J hm Tf Ev₀ Ev' hE hroom hjets B
        covered
        (additivePrefixPlan hmodel X G word pd Rq).backgroundTruncation
        (by
          intro l sign j t ht matchAt
          change (0 : ℝ) < max 0 t.budget + 1
          positivity)
        (additivePrefixPlan hmodel X G word pd Rq).backgroundTruncation_terms
    have hDb_ready : ∀ i u, Db.threshold.Ready (T.test i).path u → Hextra.Ready (T.test i).path u := by
      intro i u hready
      rw [hDb_threshold] at hready
      exact fun e he => hready e (hBextra e he)
    exact ⟨Ev', Db, fun i => (hE i).lift.trans ((hEv₀lift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((Tf.test i).room_ordinary_range hz).1,
        hroom ((Tf.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      fun t ht => (htrD t ht).trans (htrB t ht),
      fun l sign j t ht matchAt => (hbtD l sign j t ht matchAt).trans (additive_sourcePrefixTruncation_local
        (((additivePrefixJet hmodel X G word pd).toCore hm).backgroundAtlas l).tree sign j 0 t.budget),
      hcut_sources, ⟨numericalChartFrameEnteringCosts_of_cutoff Tf Db hcut_sources, hscale Db hDb_ready⟩, hsafe hB⟩
  exact main T (T.weaken_self _).symm flag

/-- The additive jet on its explicit prefix data has the named bounds at its chart frame, core and plans. -/
theorem additive_plannedBoundsPremise (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (hE : FlagChartRegular (additiveChartExtension G)) :
    PlannedBoundsAll (additiveChartExtension G) hE
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)) := by
  intro Rq O refines ι A _ rooms seed
  obtain ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    additive_plannedBounds hmodel X G word Rq O refines A rooms seed
  exact ⟨Ev, Db, lift, frame, truncations, backgrounds, cutoffs, control, fun i u after ready =>
    safe i u (((A.test i).path_backstep.trans_eq (A.test i).geometry_backstep.symm).trans_lt after) ready⟩

/-- **The canonical additive chart dispersal is a primitive leaf in its own chart frame**: its core and plans, those of
the explicit prefix data, have the laws of chart plans and the named bounds. -/
theorem canonicalAdditive_dispersalLeaf (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    DispersalLeaf (Hilbert16.RawPackets.canonicalAdditiveChartDispersal hmodel X G word) :=
  ⟨canonicalAdditive_planLaws hmodel X G word, additive_plannedBoundsPremise hmodel X G word (flagChartRegular _)⟩

/-- **The packet of additive charge data in its chart frame is a primitive leaf**: its core is the core of the raw jet
on the explicit prefix data, and it has chart plans and the named bounds. -/
theorem exists_canonicalAdditiveChartLeaf (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ∃ U : ChartFramePacket G word (additiveChartExtension G)
        (Hilbert16.RawPackets.canonicalAdditiveChartDispersal hmodel X G word).freeDomain,
      U.core = (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G) ∧ ChartPlans U ∧ PlannedChartBounds U := by
  obtain ⟨U, hcore, -, -, -, -, plans, bounds⟩ := (canonicalAdditive_dispersalLeaf hmodel X G word).exists_chartLeaf
  exact ⟨U, hcore, plans, bounds⟩

#print axioms prefixTruncation_eq_of_cutoff
#print axioms additive_sourcePrefixTruncation_local
#print axioms additive_columnRawBounds_truncated
#print axioms exists_additiveSeed_of_flag
#print axioms additive_plannedBounds
#print axioms additive_plannedBoundsPremise
#print axioms canonicalAdditive_dispersalLeaf
#print axioms exists_canonicalAdditiveChartLeaf

end Hilbert16.CleanRoom.JointGrowth
