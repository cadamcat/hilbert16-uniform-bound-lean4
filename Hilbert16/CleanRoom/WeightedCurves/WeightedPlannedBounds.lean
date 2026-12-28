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
import Hilbert16.CleanRoom.Calculus.WeakenSame
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.WeightedCurves.OverlayGoodColumns
import Hilbert16.CleanRoom.WeightedCurves.WeightedCurveSweeps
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
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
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
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.RawEvaluation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Collars
import Hilbert16.SafeColumns.Columns
/-! # Bounds of a weighted chart at the demands of a plan, safe on the curve safe sets

On every family of controls which pay a plan of a weighted chart, at the demands of the plan, with tests in the chart
rooms, every flag evaluation has an evaluation with its lifts and the backgrounds of the frame, and for every
`δ ∈ (0, 1/2]` differentiated bounds with the source truncations, only cutoff sources and their cross control, whose
ready columns after the common start are safe wherever the real source input of the column is `2δ`-safe for every
sweep of the weighted chart along curves and the real source inputs on the entering window of every active
exceptional band are `2δ`-safe for the sweeps that band owns. The flag evaluations are extended to raw evaluations
covered by one chart threshold of the family (as for a charge chart), their raw domains restricted to the retained
rooms and re-evaluated with the backgrounds of the frame, and the bounds are those of the frame overlay
(`MixedWeightedChart.exists_overlay_differentiatedBounds_truncated`) at the overlay sweeps with their values; their safe
columns are read on the curve safe sets by `MixedWeightedChart.overlay_safeAt_of_curveSafe`.
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:91–112,149–205`; `04-calculus.tex:90–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- **Active entering windows are short in time.** For a controlled family, `G` positive and at least its common
bound, and the thresholds `F₀ D₀` of `FamilyCommonSafeColumns.exists_collar_bounds` at `G`, the start floor, the window
constant `C`, some `δ`, a length `L` and the polylog bound: at a column `u` after the common start where the reference
logarithm of an active exceptional band `j` is at least `F₀`, every point `t` after the common start on the entering
window of `j` about `u` lies within `L / 4` of `u`. The preceding reference logarithm moves at speed at least
`e^D e^{-B} / G` with `D` the exceptional constant, and the window has width `C log (2 + D)` in it.
Source: `02-flags.tex:852–877`; `03-separation.tex:149–172`. -/
theorem entering_window_close {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    (G C δ L F₀ D₀ : ℝ) (hG : 0 < G) (hGT : T.commonBound ≤ G) (hC : 0 ≤ C)
    (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) (hF₀D : D₀ ≤ Real.exp (F₀ / 2))
    (hDspec : ∀ D, D₀ ≤ D → 1 ≤ D ∧ G < D ∧
      2 * C * G * Real.exp T.startFloor * D * Real.exp (-D) ≤ L / 4 ∧
      (4 * G ^ 2 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
        (D ^ (T.polylogBound + 2) * Real.exp (-D)) ≤ 1 ∧
      (4 * G ^ 3 * Real.exp 1 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
        (D ^ (T.polylogBound + 4) * Real.exp (-D)) ≤ δ / 2)
    (i : ι) (j : Fin m) (hj : 0 < j.val) (u : ℝ) (hus : (T.test i).geometry.commonStart < u)
    (hfF₀ : F₀ ≤ (T.test i).path.referenceLog j u)
    (hactive : (T.test i).path.scale j u /
      Real.rpow ((T.test i).path.referenceLog j u) ((T.test i).geometry.sidePower + 3) <
        (T.test i).path.enteringExceptional j)
    (t : ℝ) (ht : (T.test i).geometry.commonStart < t)
    (hwin : |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ t -
      (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        C * Real.log (2 + (T.test i).path.enteringExceptional j)) :
    |t - u| ≤ L / 4 := by
  let P := (T.test i).path
  let geo := (T.test i).geometry
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := P.enteringExceptional j
  let f := P.referenceLog j u
  have hroom : ∀ s, geo.commonStart < s → (geo.room true j).start < s := by
    intro s hs
    rwa [geo.common_start]
  have hf1 : 1 < f := geo.reference_positive true j j u (hroom u hus)
  have hgeoG : geo.constant ≤ G := (T.geometry_bound i).trans hGT
  have hK : geo.sidePower + 3 ≤ 7 := by linarith [geo.sidePower_upper]
  have hactive' : Real.exp f / Real.rpow f (geo.sidePower + 3) < D := hactive
  obtain ⟨hDf, _, _⟩ := SafeColumns.exceptional_controls_owner hf1.le hfF₀ hF₀7 hK hactive'
  have hDD₀ : D₀ ≤ D := hF₀D.trans (le_of_lt (lt_of_le_of_lt
    (Real.exp_le_exp.mpr (by linarith)) hDf))
  obtain ⟨hD1, hGD, hWsmall, _, _⟩ := hDspec D hDD₀
  have hrefp := SafeColumns.differentiable_and_deriv (P.referenceLog_smooth p)
  have hspeed : ∀ s, geo.commonStart < s →
      Real.exp D * Real.exp (-T.startFloor) / G ≤ P.rate p s := by
    intro s hs
    have hgc : geo.constant < D := hgeoG.trans_lt hGD
    have h1 := geo.exceptional_large_speed true j hj s (hroom s hs) hgc
    have hfloor := T.start_floor i true j hj
    rw [geo.common_start] at hfloor
    have hexp : Real.exp (-T.startFloor) ≤ Real.exp (s - P.anchor) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc Real.exp D * Real.exp (-T.startFloor) / G
        ≤ Real.exp D * Real.exp (s - P.anchor) / geo.constant := by
          apply div_le_div₀ (by positivity) (by gcongr) geo.constant_positive hgeoG
      _ ≤ P.rate p s := h1
  let W := 2 * C * G * Real.exp T.startFloor * D * Real.exp (-D)
  have htu : |t - u| ≤ W := by
    have hc : 0 < Real.exp D * Real.exp (-T.startFloor) / G := by positivity
    have h1 := SafeColumns.mul_abs_sub_le_of_le_deriv hrefp.1 (s0 := min u t)
      (fun s hs => hspeed s (lt_of_lt_of_le (lt_min hus ht) hs)) hc.le
      (min_le_left _ _) (min_le_right _ _)
    have hlog : Real.log (2 + D) ≤ 2 * D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + D by linarith)
      linarith
    have h2 : Real.exp D * Real.exp (-T.startFloor) / G * |t - u| ≤ C * (2 * D) :=
      h1.trans (hwin.trans (mul_le_mul_of_nonneg_left hlog hC))
    have heq : W = C * (2 * D) / (Real.exp D * Real.exp (-T.startFloor) / G) := by
      dsimp [W]
      rw [Real.exp_neg, Real.exp_neg]
      field_simp
    rw [heq, le_div_iff₀ hc]
    linarith
  exact htu.trans hWsmall

/-- From flag evaluations of a weighted chart on a family covered by one chart threshold, evaluations with the same
lifts which cover the family. -/
theorem MixedWeightedChart.exists_seed_of_flag (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {Q : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b Q ι)
    (flag : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ChartComparison e)
    (covered : ∀ i, ChartCovered (X.jet array) (T.test i) H)
    (hroom : Q.ordinary.larger ⊆ X.extension.domain) :
    ∃ seed : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i),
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
    PlannedFrom.rawEvaluation_exists_with_terminalLift_eventually (X.jet array) X.nodes_pos
      (T.test i) (flag i) (fun sign => (flag i).lift sign ⟨0, X.nodes_pos⟩) H (covered i) (ready i) hroom
      (X.raw_domain_retag array)
  refine ⟨fun i => (flag i).extend (raw i), fun _ => rfl, H, expr, ?_⟩
  intro i z window
  apply PacketEvaluation.coverAtOfWindow
  change (T.test i).InWindow (raw i).coverageThreshold z.re
  rw [hbound i]
  exact window

set_option maxHeartbeats 1600000 in
/-- **Bounds of a weighted chart at the demands of a plan, safe on the curve safe sets.** On every family of controls
which pay a plan, with tests in the chart rooms, for flag evaluations and every `δ ∈ (0, 1/2]`: evaluations with their
lifts and the backgrounds of the frame, and bounds with the source truncations, no source with a join and their cross
control, whose ready columns after the common start are safe where the real source input of the column is `2δ`-safe
for every sweep of the weighted chart along curves and, for every active exceptional band `j`, the real source inputs
within `len` of the column on its entering window (collar window constant of the controls) are `2δ`-safe for the
sweeps owned by `j`; for that, the threshold of the bounds carries a floor of the reference logarithms past which every
active entering window lies within `len` of its column (`entering_window_close`).
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:91–112,149–205`; `04-calculus.tex:90–158`. -/
theorem MixedWeightedChart.weighted_plannedBounds (X : MixedWeightedChart word A) (columns : X.ColumnSweeps)
    (array : PairedArray m n b) (harray : array = X.array) (Rq O : PacketRequest m n k b)
    (hO : (X.plan array Rq).working.Refines (O.withItems (X.plan array Rq).working))
    {ι : Type} (Af : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms X.extension ((Af.withItems (X.plan array Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos)
      ((Af.withItems (X.plan array Rq).working).test i))
    (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (len : ℝ) (hlen : 0 < len) :
    ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((Af.withItems (X.plan array Rq).working).test i))
      (Db : DifferentiatedPacketBounds (Af.withItems (X.plan array Rq).working) Ev),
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
  let W := (X.plan array Rq).working
  let Ow := O.withItems W
  let T := Af.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation ((X.jet array).toCore X.nodes_pos) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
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
    obtain ⟨Db, hDH, hcut, hsafe, htr, hbt⟩ := X.exists_overlay_differentiatedBounds_truncated array harray hO T
      covers rooms seed E' hE window Sw hSdet Hc hHc δ hδ hδ2
    have hDHdom : ∀ e ∈ H_dom.comparisons, e ∈ Db.threshold.comparisons :=
      fun e he => hDH e (List.mem_append_left _ he)
    refine ⟨E', Db, fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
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

#print axioms entering_window_close
#print axioms MixedWeightedChart.exists_seed_of_flag
#print axioms MixedWeightedChart.weighted_plannedBounds

end Hilbert16.MixedLayers
