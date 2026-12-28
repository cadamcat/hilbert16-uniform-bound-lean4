import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.AngularMixedOverlayPrecision
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.WeightedCurves.OverlayGoodColumns
import Hilbert16.CleanRoom.WeightedCurves.WeightedChartCertificate
import Hilbert16.CleanRoom.WeightedCurves.WeightedCurveSweeps
import Hilbert16.CleanRoom.WeightedCurves.WeightedPlannedBounds
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Pending.ControlledCoverage
import Hilbert16.MixedLayers.Weighted.Pending.FamilyCoverageOfControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.ScaleDomination
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomRawBounds
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed rates of planned mixed replies

On the exact chart evaluation the rates of the detuned overlay bounds
are kept along with the canonical cuts and safe columns. The safe
columns are read on the original curve sweeps and entering windows.
Source: 08-mixed.tex:579–644,1138–1225,1285–1297; 03-separation.tex:91–112,149–205;
04-calculus.tex:90–158,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

set_option maxHeartbeats 1600000 in
/-- The measured mixed chart bounds at their original safe windows. -/
theorem MixedWeightedChart.weighted_plannedBounds_atItems (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (harray : array = X.array) (inventory : Finset (Bool × PacketLabel m)) (depth : ℕ) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ Rq : PacketRequest m n k b,
    requestedMainLabels (X.plan array Rq).working ⊆ inventory →
    (X.plan array Rq).working.derivatives.sup List.length ≤ depth → ∀ (O : PacketRequest m n k b)
    (hO : (X.plan array Rq).working.Refines (O.withItems (X.plan array Rq).working))
    {ι : Type} (Af : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms X.extension ((Af.withItems (X.plan array Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos)
      ((Af.withItems (X.plan array Rq).working).test i))
    (δ : ℝ) (_hδ : 0 < δ) (_hδ2 : δ ≤ 1 / 2) (len : ℝ) (_hlen : 0 < len),
    ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((Af.withItems (X.plan array Rq).working).test i))
      (Db : DifferentiatedPacketBounds (Af.withItems (X.plan array Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation X.extension (flagChartRegular X.extension) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (Af.withItems (X.plan array Rq).working) Db ∧
      ∀ i u, (Af.test i).geometry.commonStart < u → Db.threshold.Ready (Af.test i).path u →
        packetRealSourcePath (Af.test i) u ∈ (X.curveSweeps columns array Rq).SafeFor (fun _ => True) δ →
        (∀ (j : Fin m) (hj : 0 < j.val),
          (Af.test i).path.scale j u / Real.rpow ((Af.test i).path.referenceLog j u)
              ((Af.test i).geometry.sidePower + 3) < (Af.test i).path.enteringExceptional j →
          ∀ v ∈ Icc (u - len) (u + len),
            |(Af.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
                (Af.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
              O.collarWindowConstant * Real.log (2 + (Af.test i).path.enteringExceptional j) →
            packetRealSourcePath (Af.test i) v ∈
              (X.curveSweeps columns array Rq).SafeFor
                (fun c => (X.curveSweeps columns array Rq).owner c = j) δ) →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  classical
  obtain ⟨precision, hprecision, readOverlay⟩ :=
    X.exists_overlay_differentiatedBounds_atItems array harray inventory depth
  refine ⟨precision, hprecision, ?_⟩
  intro Rq limited bounded O hO ι Af rooms flag δ hδ hδ2 len hlen
  let W := (X.plan array Rq).working
  let Ow := O.withItems W
  let T := Af.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
        Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
        (∀ i, (Ev i).lift = (flag' i).lift) ∧
        (∀ i, ChartFrameBackgroundEvaluation X.extension (flagChartRegular X.extension) (Ev i)) ∧
        (∀ t ht, (Db.transition t ht).truncation =
          sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget) ∧
        (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        NumericalChartFrameCrossControl T' Db ∧
        ∀ i u, (T'.test i).geometry.commonStart < u → Db.threshold.Ready (T'.test i).path u →
          packetRealSourcePath (T'.test i) u ∈ (X.curveSweeps columns array Rq).SafeFor (fun _ => True) δ →
          (∀ (j : Fin m) (hj : 0 < j.val),
            (T'.test i).path.scale j u / Real.rpow ((T'.test i).path.referenceLog j u)
                ((T'.test i).geometry.sidePower + 3) < (T'.test i).path.enteringExceptional j →
            ∀ v ∈ Icc (u - len) (u + len),
              |(T'.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
                  (T'.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
                Ow.collarWindowConstant * Real.log (2 + (T'.test i).path.enteringExceptional j) →
              packetRealSourcePath (T'.test i) v ∈
                (X.curveSweeps columns array Rq).SafeFor
                  (fun c => (X.curveSweeps columns array Rq).owner c = j) δ) →
          SafeColumn (Ev i) Db.threshold Db.constant u := by
    rintro T' rfl flag'
    let Tp := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    let R₀ := weightedColumnRequest Rq Ow
    have hQP := X.plan_columnControls_refines array hO
    let Tq := Tp.weaken hQP rfl
    obtain ⟨H, expr, covered⟩ :=
      X.familyCoverage_of_controlled array (X.controlledCoverage array) R₀ Tq
        (fun i => RequestBoundsRestriction.chartRooms_weaken hQP
          (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
            (rooms i)))
    have hc : ∀ i, ChartCovered (X.jet array) (Tp.test i) H :=
      fun i => RequestBoundsRestriction.chartRawCovered_unweaken (Tp.test i) hQP
        rfl rfl rfl (covered i)
    have hroom : ((X.plan array Rq).working.frameOverlay Ow).ordinary.larger ⊆ X.extension.domain :=
      (X.overlay_room_controls array hO).2.2.2
    obtain ⟨whole, lift, hwhole⟩ := X.exists_seed_of_flag array Tp flag' H expr hc hroom
    choose seed hseedLift _terminal preserve hseedDom using
      fun i => (whole i).exists_raw_domains_in_retained_rooms_window
    have window : PacketFamilyCoverage Tp seed := by
      obtain ⟨H₀, expr₀, cover⟩ := hwhole
      exact ⟨H₀, expr₀, fun i z time => preserve i z (cover i z time)⟩
    choose E' hE _retained using fun i =>
      exists_chartReevaluation_with_terminalLift (X.jet array) X.nodes_pos (Tp.test i)
      (seed i) (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    have hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
          z ∈ ((T.test i).geometry.room sign' j).domain := by
      intro i s α z hz
      rw [(hE i).domain] at hz
      obtain ⟨s, j, hj, hz'⟩ := hseedDom i s α z hz
      exact ⟨s, j, hj, (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz'⟩
    have covers : T.Covers (X.plan array Rq).comparisons := by
      intro e he
      change e ∈ ([] : List (RateExpression m)) at he
      simp at he
    obtain ⟨Sw, hvalue, howner, hoffset, hperiod, hSdet⟩ := X.exists_overlay_poleSweeps_real array hO T E'
    obtain ⟨Kr, H_dom, hKr, hHdom, hraw⟩ := X.overlay_nonterminal_rawBounds array hO T rooms seed E' hE
    obtain ⟨F₀, D₀, _, hF₀7, hF₀D, hDspec⟩ := FamilyCommonSafeColumns.exists_collar_bounds Tp.commonBound
      Tp.startFloor Ow.collarWindowConstant 1 (4 * len) Tp.polylogBound one_pos (by linarith)
    let Hw : List (RateExpression m × ℝ) := (List.finRange m).map fun j => (RateExpression.logarithm j, F₀)
    let Hc : RateThreshold m := ⟨H_dom.comparisons ++ Hw⟩
    have hHc : ∀ e ∈ Hc.comparisons, ∃ t ∈ Tp.threshold.comparisons, e.1 = t.1 := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hHdom e h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
        obtain ⟨t, ht, hte⟩ := Tp.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
    obtain ⟨Db, sourcePrecision, joinPrecision, hDH, hcut, hsafe, htr, hbt⟩ :=
      readOverlay Rq limited bounded hO T covers rooms seed E' hE window Sw hSdet Hc hHc δ hδ hδ2
    have hDHdom : ∀ e ∈ H_dom.comparisons, e ∈ Db.threshold.comparisons :=
      fun e he => hDH e (List.mem_append_left _ he)
    refine ⟨E', Db, sourcePrecision, joinPrecision, fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((Tp.test i).room_ordinary_range hz).1,
        hroom ((Tp.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      htr, hbt, hcut,
      X.overlay_crossControl array harray hO T seed E' hE hdom Kr H_dom hKr hraw Db hDHdom hcut, ?_⟩
    intro i u hu hready column windows
    refine hsafe i u hu hready (X.overlay_safeAt_of_curveSafe columns array Rq Tp Sw hvalue howner hoffset
      hperiod _ δ hδ.le i u hu column ?_)
    intro j hj hact v hv hwin
    have hF : F₀ ≤ (Tp.test i).path.referenceLog j u := by
      have h := hready (RateExpression.logarithm j, F₀)
        (hDH _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
      simpa [RateExpression.eval] using h
    have hclose := entering_window_close Tp.commonBound Ow.collarWindowConstant 1 (4 * len) F₀ D₀
      Tp.commonBound_positive le_rfl Ow.collarWindowConstant_positive.le hF₀7 hF₀D hDspec i j hj u hu hF hact
      v hv hwin
    have hmem : v ∈ Icc (u - len) (u + len) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hclose
      constructor <;> linarith
    exact windows j hj hact v hmem hwin
  exact main T (T.weaken_self _).symm flag

/-- Read the finite inventory at a single prescribed request. -/
theorem MixedWeightedChart.weighted_plannedBounds_with_precision (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (harray : array = X.array) (Rq : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (X.plan array Rq).working.Refines (O.withItems (X.plan array Rq).working))
    {ι : Type} (Af : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms X.extension ((Af.withItems (X.plan array Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos)
      ((Af.withItems (X.plan array Rq).working).test i))
    (δ : ℝ) (_hδ : 0 < δ) (_hδ2 : δ ≤ 1 / 2) (len : ℝ) (_hlen : 0 < len),
    ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((Af.withItems (X.plan array Rq).working).test i))
      (Db : DifferentiatedPacketBounds (Af.withItems (X.plan array Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation X.extension (flagChartRegular X.extension) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (Af.withItems (X.plan array Rq).working) Db ∧
      ∀ i u, (Af.test i).geometry.commonStart < u → Db.threshold.Ready (Af.test i).path u →
        packetRealSourcePath (Af.test i) u ∈ (X.curveSweeps columns array Rq).SafeFor (fun _ => True) δ →
        (∀ (j : Fin m) (hj : 0 < j.val),
          (Af.test i).path.scale j u / Real.rpow ((Af.test i).path.referenceLog j u)
              ((Af.test i).geometry.sidePower + 3) < (Af.test i).path.enteringExceptional j →
          ∀ v ∈ Icc (u - len) (u + len),
            |(Af.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
                (Af.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
              O.collarWindowConstant * Real.log (2 + (Af.test i).path.enteringExceptional j) →
            packetRealSourcePath (Af.test i) v ∈
              (X.curveSweeps columns array Rq).SafeFor
                (fun c => (X.curveSweeps columns array Rq).owner c = j) δ) →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  let W := (X.plan array Rq).working
  obtain ⟨precision, positive, serve⟩ :=
    MixedWeightedChart.weighted_plannedBounds_atItems X columns array harray (requestedMainLabels W) (W.derivatives.sup List.length)
  exact ⟨precision, positive, serve Rq Finset.Subset.rfl le_rfl⟩

#print axioms MixedWeightedChart.weighted_plannedBounds_atItems

/-- At the exact weighted chart plan the same positive rates serve the
given good sets. -/
theorem MixedWeightedChart.weighted_chartBoundsAtPrecision (X : MixedWeightedChart word A)
    (columns : X.ColumnSweeps) (array : PairedArray m n b) (harray : array = X.array)
    {V : Set (Space k)} (U : ChartFramePacket A word X.extension V)
    (hcore : U.core = (X.jet array).toCore X.nodes_pos) (hplan : HEq U.data.plan (X.plan array))
    (Rq : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧
      PlannedChartBoundsAtPrecision U (X.goodSets columns array) PacketRequest.safeIntervalLength Rq precision 1 := by
  obtain ⟨precision, hprecision, read⟩ := X.weighted_plannedBounds_with_precision columns array harray Rq
  have transport : ∀ (core : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R),
      core = (X.jet array).toCore X.nodes_pos → HEq plan (X.plan array) →
      PlannedBoundsWithinAtPrecision X.extension U.regular core plan (X.goodSets columns array)
        PacketRequest.safeIntervalLength Rq precision 1 := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    intro O refines ι Af _ rooms seed
    obtain ⟨Ev, Db, rate, join, lift, frame, trunc, back, cut, cross, safe⟩ :=
      read O refines Af rooms seed (X.goodDetuning columns array Rq)
        (X.goodDetuning_pos columns array Rq) (X.goodDetuning_le_half columns array Rq) O.safeIntervalLength
        O.safeIntervalLength_positive
    exact ⟨Ev, Db, rate, join, lift, frame, trunc, back, cut, cross,
      fun i u start ready good => safe i u start ready good.column good.window⟩
  exact ⟨precision, hprecision, transport U.core U.data.plan hcore hplan⟩

#print axioms MixedWeightedChart.weighted_plannedBounds_with_precision
#print axioms MixedWeightedChart.weighted_chartBoundsAtPrecision

end Hilbert16.MixedLayers
