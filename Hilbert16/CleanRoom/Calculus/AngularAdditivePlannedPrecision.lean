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
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TransitionsAtPlan
import Hilbert16.AdditiveA.Pending.PrefixCoverage
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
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
import Hilbert16.CleanRoom.Calculus.AdditiveChartLeaf
import Hilbert16.CleanRoom.Calculus.AngularAdditivePathRate
import Hilbert16.CleanRoom.Calculus.AngularAdditiveSources
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.AngularRawBoundsPrecision
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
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
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed rates of planned additive replies

The family on the frame overlay has the planned labels and derivative
words. Its differentiated estimates retain the fixed raw source rate,
the unit join precision, the canonical cuts and safe columns.
Source: 06-additive.tex:1436–1587; 03-separation.tex:91–112,149–204;
04-calculus.tex:90–158,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.AdditiveA

open private additivePrefix_overlayScaleDomination from Hilbert16.AdditiveA.Pending.PrefixColumnStructure

open private additivePrefix_presentRoomGrowth_withThreshold additivePrefix_rootCover_withThreshold from
  Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RawBoundsWithThreshold

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The raw additive column bounds retain a prescribed cutoff exponent. -/
theorem additive_columnRawBounds_atRate (hmodel : IsAdditiveModel model)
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
    (hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (defect : ∀ {ι' : Type} (T' : ControlledPacketTests F b
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working ι')
      (seed' E'' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) (T'.test i)),
      (∀ i, ChartTestRooms (additiveChartExtension G) (T'.test i)) →
      (∀ i, ChartReevaluation
        (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
        (additiveMap_nodes_pos hmodel G) (T'.test i) (seed' i) (E'' i)) →
      AdditiveDefectEvent hmodel X G word R T' E'' c₀) :
    ∃ B : RawPacketBounds T E', B.sourcePrecision = min c₀ 1 ∧ (∀ t ht, (B.transition t ht).truncation =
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
  obtain ⟨B, htr, rate, hEv, hEx⟩ := exists_rawPacketBounds_planned_with_precision T E'
    (fun i sign r _ => chartNormalization (E' i) sign r)
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).truncation
    (eventually_scale_large T)
    (eventuallyInThreshold_mono hgrowth fun _ _ h => ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (additivePrefix_columnTransitions hmodel X G word R T seed E' hT hrooms hE window)
    (min c₀ 1)
    (additivePrefix_columnSources_atRate hmodel X G word R T seed E' hT hrooms hE window hc₀
      (defect T seed E' hrooms hE))
    _ (eventuallyInThreshold_and T hEvery (eventuallyInThreshold_and T hextra window.event))
  exact ⟨B, rate, fun t ht => (htr t ht).trans (additive_sourcePrefixTruncation_local
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)).tree t.sign t.band t.prefixValues t.budget), hEv, hEx⟩

set_option maxHeartbeats 1600000 in
/-- The measured additive reply at the exact working cut. -/
theorem additive_plannedBounds_atItems (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (inventory : Finset (Bool × PacketLabel m)) (depth : ℕ) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ Rq : PacketRequest m n k b,
    requestedMainLabels (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working ⊆ inventory →
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working.derivatives.sup List.length ≤ depth → ∀ (O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working.Refines
      (O.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (additiveChartExtension G)
      ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i)),
    ∃ (Ev : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G))
        ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i))
      (Db : DifferentiatedPacketBounds
        (A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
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
  obtain ⟨rate, hrate, readRate⟩ :=
    additivePrefix_weightedDefect_bound_of_labels hmodel X G word inventory depth
  refine ⟨min rate 1, lt_min hrate one_pos, ?_⟩
  intro Rq limited bounded O hO ι A rooms flag
  let W := (additivePrefixPlan hmodel X G word pd Rq).working
  let Ow := O.withItems W
  let T := A.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation (J.toCore hm) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation (J.toCore hm) (T'.test i)) (Db : DifferentiatedPacketBounds T' Ev),
        Db.sourcePrecision = min rate 1 ∧ Db.joinPrecision = 1 ∧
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
    have labels : requestedMainLabels (additivePrefixPlan hmodel X G word pd (Rq.frameOverlay Ow)).working ⊆
        requestedMainLabels W := by
      rw [hp] <;> exact Finset.Subset.rfl
    have order : (additivePrefixPlan hmodel X G word pd (Rq.frameOverlay Ow)).working.derivatives.sup List.length ≤
        W.derivatives.sup List.length := by
      rw [hp] <;> exact le_rfl
    obtain ⟨B, rawPrecision, htrB, hB, hBextra, covered⟩ :=
      additive_columnRawBounds_atRate hmodel X G word (Rq.frameOverlay Ow) P hp Tf Ev₀ Ev'
        (by intro e he; change e ∈ ([] : List (RateExpression m)) at he; simp at he)
        (fun i => RequestBoundsRestriction.chartRooms_weaken
          (PacketRequest.frameOverlay_refines_right hO) (rooms i)) hE window Hextra hHextra hrate
        (readRate (Rq.frameOverlay Ow) (labels.trans limited) (order.trans bounded))
    obtain ⟨Db, htrD, hbtD, hsafe, hDb_threshold, _, hcut_sources, sourceEq, joinEq, _⟩ :=
      exists_chartBounds_of_rawBounds_numerical J hm Tf Ev₀ Ev' hE hroom hjets B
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
    exact ⟨Ev', Db, sourceEq.trans rawPrecision, joinEq, fun i => (hE i).lift.trans ((hEv₀lift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((Tf.test i).room_ordinary_range hz).1,
        hroom ((Tf.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      fun t ht => (htrD t ht).trans (htrB t ht),
      fun l sign j t ht matchAt => (hbtD l sign j t ht matchAt).trans (additive_sourcePrefixTruncation_local
        (((additivePrefixJet hmodel X G word pd).toCore hm).backgroundAtlas l).tree sign j 0 t.budget),
      hcut_sources, ⟨numericalChartFrameEnteringCosts_of_cutoff Tf Db hcut_sources, hscale Db hDb_ready⟩, hsafe hB⟩
  exact main T (T.weaken_self _).symm flag

/-- Read the finite inventory at a single prescribed request. -/
theorem additive_plannedBounds_with_precision (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (Rq : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working.Refines
      (O.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (additiveChartExtension G)
      ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i)),
    ∃ (Ev : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G))
        ((A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working).test i))
      (Db : DifferentiatedPacketBounds
        (A.withItems (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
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
  let W := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) Rq).working
  obtain ⟨precision, positive, serve⟩ :=
    additive_plannedBounds_atItems hmodel X G word (requestedMainLabels W) (W.derivatives.sup List.length)
  exact ⟨precision, positive, serve Rq Finset.Subset.rfl le_rfl⟩

#print axioms additive_plannedBounds_atItems

/-- The additive chart reads the measured reply at the exact core and plan. -/
theorem additive_chartBoundsAtPrecision (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {V : Set (Space k)} (U : ChartFramePacket G word (additiveChartExtension G) V)
    (hcore : U.core = (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G))
    (hplan : HEq U.data.plan (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)))
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)))
    (width : PacketRequest m n k b → ℝ) (Rq : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ PlannedChartBoundsAtPrecision U Good width Rq precision 1 := by
  obtain ⟨precision, hprecision, read⟩ := additive_plannedBounds_with_precision hmodel X G word Rq
  have transport : ∀ (core : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R),
      core = (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G) →
      HEq plan (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)) →
      PlannedBoundsWithinAtPrecision (additiveChartExtension G) U.regular core plan Good width Rq precision 1 := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    intro O refines ι A _ rooms seed
    obtain ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
      read O refines A rooms seed
    exact ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control,
      fun i u after ready _ =>
        safe i u (((A.test i).path_backstep.trans_eq (A.test i).geometry_backstep.symm).trans_lt after) ready⟩
  exact ⟨precision, hprecision, transport U.core U.data.plan hcore hplan⟩

#print axioms additive_columnRawBounds_atRate
#print axioms additive_plannedBounds_with_precision
#print axioms additive_chartBoundsAtPrecision

end Hilbert16.CleanRoom.JointGrowth
