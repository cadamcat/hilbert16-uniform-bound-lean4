import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-! # Coverage of weighted charts at fixed finite controls -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

private def mergeCoverageThresholds : List (RateThreshold m) → RateThreshold m
  | [] => ⟨[]⟩
  | H :: Hs => ⟨H.comparisons ++ (mergeCoverageThresholds Hs).comparisons⟩

private theorem mergeCoverageThresholds_ready_mem
    {P : FreePath F} {u : ℝ} {Hs : List (RateThreshold m)} {H : RateThreshold m}
    (hmem : H ∈ Hs) (hready : (mergeCoverageThresholds Hs).Ready P u) : H.Ready P u := by
  induction Hs with
  | nil => simp at hmem
  | cons H₀ Hs ih =>
      simp only [mergeCoverageThresholds, List.mem_cons] at hmem
      simp only [mergeCoverageThresholds, RateThreshold.Ready] at hready ⊢
      rcases hmem with rfl | hmem
      · intro e he
        exact hready e (List.mem_append.mpr (Or.inl he))
      · exact ih hmem (fun e he => hready e (List.mem_append.mpr (Or.inr he)))

private theorem mergeCoverageThresholds_comparisons
    {Hs : List (RateThreshold m)}
    (hvalid : ∀ H ∈ Hs, ∀ e ∈ H.comparisons, ChartComparison e) :
    ∀ e ∈ (mergeCoverageThresholds Hs).comparisons, ChartComparison e := by
  induction Hs with
  | nil => simp [mergeCoverageThresholds]
  | cons H Hs ih =>
      intro e he
      simp only [mergeCoverageThresholds, List.mem_append] at he
      rcases he with he | he
      · exact hvalid H (by simp) e he
      · apply ih
        · intro H' hH'
          exact hvalid H' (by simp [hH'])
        · exact he

private theorem exists_base_factor_bound
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ t,
      ‖(X.basePres ν hν).factor t w‖ ≤ K₁ := by
  have h4 : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆
      (X.basePres ν hν).ordinaryDomain := by
    rw [X.basePres_ordinary, show 2 * (2 * X.radius) = 4 * X.radius by ring]
    exact X.ball_inside
  choose Kt hKt using fun t : Fin (X.basePres ν hν).count =>
    exists_bound_of_ball_inside ((X.basePres ν hν).factor_analytic t)
      (by linarith [X.radius_pos]) h4
  have hsub : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
      Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
    Metric.ball_subset_ball (by nlinarith [X.radius_pos])
  refine ⟨∑ t, |Kt t|, fun w hw t => (hKt t w (hsub hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun t => |Kt t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)

private theorem plan_room
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b)
    (T : PacketTest F n b (X.plan array R').working)
    (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    T.ordinary.value z ∈ X.planRoom array (X.plan array R').working := by
  exact fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
    ((T.room_ordinary_range hz).2)

private theorem flagScale_input_ne_zero
    {R : PacketRequest m n k b} (X : MixedWeightedChart word A)
    (T : PacketTest F n b R) (z : ℂ) (hm : 0 < m) (j : Fin m) :
    flagScales X.extension (T.input z) j ≠ 0 := by
  have hfree : ∀ s : Fin k, complexFreePart (T.input z) s ≠ 0 := by
    intro s
    simp only [PacketTest.input, complexFreePart, Fin.append_right]
    exact Complex.exp_ne_zero _
  have hstep : ∀ V : Fin m → ℂ, ∀ l : Fin m,
      flagScaleStep F (X.extension.background (complexOrdinaryPart (T.input z)))
        (complexFreePart (T.input z)) V l ≠ 0 := by
    intro V l
    simp only [flagScaleStep]
    split_ifs with hl
    · exact hfree (Classical.choose hl)
    · exact Complex.exp_ne_zero _
  let step : (Fin m → ℂ) → (Fin m → ℂ) :=
    flagScaleStep F (X.extension.background (complexOrdinaryPart (T.input z)))
      (complexFreePart (T.input z))
  have hiter : ∀ n : ℕ, 0 < n → ∀ l : Fin m,
      (step^[n] (0 : Fin m → ℂ)) l ≠ 0 := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
        intro l
        simpa only [step, Function.iterate_succ_apply'] using hstep (step^[n] 0) l
  change (step^[m] (0 : Fin m → ℂ)) j ≠ 0
  exact hiter m hm j

private theorem castSucc_ne_zero {j : Fin m} (h : j.val ≠ 0) :
    j.castSucc ≠ (0 : Fin (m + 1)) := by
  intro hz
  apply h
  have hv := congrArg Fin.val hz
  simpa using hv

private theorem liftedFunction_cover_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : h.Representative)
    (tag : Tag) (htag : h.tag r = tag) (x : ComplexSpace d) (hx : x ∈ h.domain r) :
    ∃ r' : g.Representative, g.tag r' = tag ∧ x ∈ g.domain r' := by
  cases e
  exact ⟨r, htag, hx⟩

private theorem prefixRaw_central_eq
    (X : MixedWeightedChart word A) (sign : Bool) (α : PacketLabel m)
    (hlead : α.1.val ≤ X.lead.val) : X.prefixRaw sign α = X.centralLifted := by
  unfold MixedWeightedChart.prefixRaw
  rw [if_pos hlead]

private theorem prefixRaw_weighted_eq
    (X : MixedWeightedChart word A) (sign : Bool) (α : PacketLabel m)
    (hlead : ¬ α.1.val ≤ X.lead.val) (hν : 0 ≤ X.charge α.2)
    (hbin : α.1.val < X.binLimit) :
    X.prefixRaw sign α = smoothLifted (FlagLift F) (n + k)
      (X.weightedDomain (X.charge α.2) hν (bandStage X.binNode α.1.val) α.1.val)
      (X.weightedValue (X.charge α.2) hν (bandStage X.binNode α.1.val) α.1.val
        (Nat.lt_succ_iff.mp α.1.isLt) α.2)
      (X.isOpen_weightedDomain (X.charge α.2) hν (bandStage X.binNode α.1.val) α.1.val)
      (X.contDiffOn_weightedValue (X.charge α.2) hν (bandStage X.binNode α.1.val)
        α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2) := by
  unfold MixedWeightedChart.prefixRaw
  rw [if_neg hlead, dif_pos hν, if_pos hbin]

private theorem prefixRaw_final_eq
    (X : MixedWeightedChart word A) (sign : Bool) (α : PacketLabel m)
    (hlead : ¬ α.1.val ≤ X.lead.val) (hν : 0 ≤ X.charge α.2)
    (hbin : ¬ α.1.val < X.binLimit) :
    X.prefixRaw sign α = ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
      ((X.rawPres (X.charge α.2) hν true (X.finalBin α.2)).extractDomain α.1.val)
      ((X.rawPres (X.charge α.2) hν true (X.finalBin α.2)).extract α.1.val
        (Nat.lt_succ_iff.mp α.1.isLt) α.2)
      ((X.rawPres (X.charge α.2) hν true (X.finalBin α.2)).isOpen_extractDomain α.1.val)
      ((X.rawPres (X.charge α.2) hν true (X.finalBin α.2)).analyticOnNhd_extract α.1.val
        (Nat.lt_succ_iff.mp α.1.isLt) α.2) := by
  unfold MixedWeightedChart.prefixRaw
  rw [if_neg hlead, dif_pos hν, if_neg hbin]

private theorem prefixRaw_negative_eq
    (X : MixedWeightedChart word A) (sign : Bool) (α : PacketLabel m)
    (hlead : ¬ α.1.val ≤ X.lead.val) (hν : ¬ 0 ≤ X.charge α.2) :
    X.prefixRaw sign α = zeroLifted (FlagLift F) (n + k) := by
  unfold MixedWeightedChart.prefixRaw
  rw [if_neg hlead, dif_neg hν]

private theorem packetControls_geometry
    {W : PacketRequest m n k b} {background : ComplexSpace n → Fin m → ℂ}
    {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (h : PacketTestControls background box M pw εm T) :
    T.geometry.constant ≤ M ∧ T.geometry.bufferPower ≤ pw ∧
      T.geometry.polylogPower ≤ pw ∧
      (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) := by
  rcases h with ⟨_, _, _, _, _, _, _, hM, hb, hp, hε, _, _⟩
  exact ⟨hM, hb, hp, hε⟩

private theorem chartControlled_of_packet
    (X : MixedWeightedChart word A)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (h : PacketTestControls X.extension.background X.boxRoom M pw εm T) :
    ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom M pw εm T := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨h1, ?_, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12, h13⟩
  · intro sign j z hz l
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using h2 sign j z hz l
  · intro sign j z hz hIm l
    simpa [MixedWeightedChart.extension, FlagChartExtension.restrict] using h6 sign j z hz hIm l

private theorem chartRooms_restrict
    (X : MixedWeightedChart word A)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (h : ChartTestRooms X.extension T) :
    ChartTestRooms (X.baseExtension.restrict X.radius X.radius_pos) T := by
  simpa [extension] using h

end MixedWeightedChart

open MixedWeightedChart

/- Fix the request and finite controls before the threshold; PacketTestControls
is the full ChartControlledTest on X.extension and X.boxRoom, including the
first two ordinary jets. Bound the fixed ordinary factors on the chart ball.
Use presentation_argument_small and label_sideWeight for the finitely many
charges, central_cover for central labels, and extract_small on the three
adjacent bins at the same smallness level. For each requested nonnegative
charge and meromorphic band, choose pole_band and pole_detuning thresholds
at that smallness before the test; merge these finitely many thresholds.
The supplied controls are the hypotheses of both pole estimates.
Final labels use their finite
final bins; terminal labels use the plan's leaf component. Combine only
thresholds depending on these fixed inputs, retaining flagBandLift.
Do not call the geometry-only coverage theorem or replace real-jet control
by geometry.error. Source: 08-mixed.tex:1138–1183,1216–1238,1285–1297;
04-calculus.tex:46–77,90–158. -/
/-- Far rooms of weighted chart tests with common finite ordinary, background
and free-path controls are covered at a threshold fixed before the test.
Source: `08-mixed.tex:1138–1183,1216–1238,1285–1297`;
`04-calculus.tex:46–77,90–158`. -/
theorem MixedWeightedChart.controlledCoverage
    (X : MixedWeightedChart word A) (array : PairedArray m n b) :
    ∀ (R : PacketRequest m n k b) (M : ℝ) (p : ℕ) (εm : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (X.plan array R).working,
          PacketTestControls X.extension.background X.boxRoom M p εm T →
          ChartTestRooms X.extension T → ChartCovered (X.jet array) T H := by
  classical
  intro R M p εm
  let W := (X.plan array R).working
  let L := (requestedMainLabels W).filter (fun l => 0 ≤ X.charge l.2.2)
  have hinputOrd : ∀ (T : PacketTest F n b W) (z : ℂ),
      complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    intro T z
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hplanRoom : ∀ (T : PacketTest F n b W) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ X.planRoom array W := by
    intro T sign j z hz
    simpa [W] using X.plan_room array R T sign j z hz
  have hboxBall : ∀ (T : PacketTest F n b W) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) := by
    intro T sign j z hz
    have hbox := (hplanRoom T sign j z hz).1
    exact Metric.ball_subset_ball (by nlinarith [X.radius_pos]) (X.boxRoom_sub hbox).2
  have hlocal : ∀ l : {l : Bool × PacketLabel m // l ∈ L},
      ∃ δ : ℝ, ∃ H : RateThreshold m, 0 < δ ∧
        (∀ e ∈ H.comparisons, ChartComparison e) ∧
        (∀ (T : PacketTest F n b W), ChartTestRooms X.extension T →
          T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) →
          ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
            H.Ready T.path z.re →
            ∀ t, ¬ (X.basePres (X.charge l.val.2.2)
              ((Finset.mem_filter.mp l.property).2)).Early j.val t →
              ‖(X.basePres (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2)).argument t (T.input z)‖ ≤ δ) ∧
        (∀ (q : ℤ) (j : ℕ) (x : ComplexSpace (n + k)),
          X.lead.val < j →
          complexOrdinaryPart x ∈ X.boxRoom →
          binModulus X.extension X.binNode x ∈ binRange q →
          (j ≤ X.binNode.val →
            (X.poleRatio (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2)).Regular
              ((X.basePres (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2)).pointAt j x) ∧
            poleRatioSector (X.poleInverseRadius (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2))
              ((X.poleRatio (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2)).value
                  ((X.basePres (X.charge l.val.2.2)
                    ((Finset.mem_filter.mp l.property).2)).pointAt j x)) ∧
            ∃ delta : ℝ, 0 < delta ∧
              (X.poleLattices (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2) j).Separated
                ((X.poleRatio (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).value
                    ((X.basePres (X.charge l.val.2.2)
                      ((Finset.mem_filter.mp l.property).2)).pointAt j x)) delta ∧
              X.detuning (X.charge l.val.2.2)
                ((Finset.mem_filter.mp l.property).2) j x ≤ δ * delta) →
          (∀ t, ¬ (X.basePres (X.charge l.val.2.2)
            ((Finset.mem_filter.mp l.property).2)).Early j t →
            ‖(X.basePres (X.charge l.val.2.2)
              ((Finset.mem_filter.mp l.property).2)).argument t x‖ ≤ δ) →
          x ∈ (X.rawPres (X.charge l.val.2.2)
            ((Finset.mem_filter.mp l.property).2) (bandStage X.binNode j) q).extractDomain j) ∧
        (∀ (j : ℕ) (x : ComplexSpace (n + k)), X.binLimit ≤ j →
          complexOrdinaryPart x ∈ X.boxRoom →
          (∀ t, ¬ (X.basePres (X.charge l.val.2.2)
            ((Finset.mem_filter.mp l.property).2)).Early j t →
            ‖(X.basePres (X.charge l.val.2.2)
              ((Finset.mem_filter.mp l.property).2)).argument t x‖ ≤ δ) →
          x ∈ (X.rawPres (X.charge l.val.2.2) ((Finset.mem_filter.mp l.property).2) true
            (X.finalBin l.val.2.2)).extractDomain j) := by
    intro l
    let ν := X.charge l.val.2.2
    have hν : 0 ≤ ν := (Finset.mem_filter.mp l.property).2
    have hl : l.val ∈ requestedMainLabels W := (Finset.mem_filter.mp l.property).1
    have hsw : (X.basePres ν hν).sideWeight ≤ W.minimumSideWeight := by
      have hsw0 := X.requested_sideWeight array R (mem_requestedMainLabels.mp hl)
      have hν' : 0 ≤ X.charge l.val.2.2 := by simpa [ν] using hν
      unfold MixedWeightedChart.labelWeight at hsw0
      rw [dif_pos hν'] at hsw0
      simpa [ν, MixedWeightedChart.charge] using hsw0
    obtain ⟨δe, hδe, hdomE⟩ := X.extract_small ν hν
    obtain ⟨δf, hδf, hdomF⟩ := X.final_small ν hν (X.finalBin l.val.2.2)
    let δ := min δe δf
    have hδ : 0 < δ := lt_min hδe hδf
    obtain ⟨K₁, hfactor⟩ := exists_base_factor_bound X ν hν
    obtain ⟨H, hHc, hH⟩ := presentation_argument_small (X.basePres ν hν) W K₁
      (fun T sign j z hz t => hfactor (T.ordinary.value z) (hboxBall T sign j z hz) t)
      (fun t ht => (FlagPresentation.le_sideWeight (X.basePres ν hν) t ht).trans hsw)
      M p εm hδ
    refine ⟨δ, H, hδ, hHc, ?_, ?_, ?_⟩
    · intro T hT hM hb hp hε sign j z hz hready t ht
      exact hH T.errorFromStart (by
        rcases hT with ⟨hbackground, hrooms, hpower, hzero⟩
        refine ⟨?_, hrooms, hpower, hzero⟩
        intro sign j z hz l
        change (T.geometry.determination sign j).background z l = _
        simpa [MixedWeightedChart.extension, FlagChartExtension.restrict,
          PacketTest.errorFromStart_ordinary] using
          hbackground sign j z hz l) hM hb hp (T.errorFromStart_error_le εm hε) sign j z hz
        hready t ht
    · intro q j x hj hbox hbin hpole hargs
      apply hdomE q j x hj hbox hbin ?_ ?_
      · intro hnode
        rcases hpole hnode with ⟨hregular, hsector, ⟨dlt, hdlt, hsep, hdet⟩⟩
        refine ⟨hregular, hsector, ⟨dlt, hdlt, hsep, ?_⟩⟩
        exact hdet.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hdlt.le)
      · intro t ht
        exact (hargs t ht).trans (min_le_left _ _)
    · intro j x hj hbox hargs
      apply hdomF j x hj hbox
      intro t ht
      exact (hargs t ht).trans (min_le_right _ _)
  choose δlocal Hlocal hδlocal hvalidLocal hargLocal hdomExtractLocal hdomFinalLocal using hlocal
  have hpolePack : ∀ (l : {l : Bool × PacketLabel m // l ∈ L}) (j : Fin m),
      ∃ Hb Hd : RateThreshold m,
        (∀ e ∈ Hb.comparisons, ChartComparison e) ∧
        (∀ e ∈ Hd.comparisons, ChartComparison e) ∧
        (X.lead < j → j ≤ X.binNode →
          ∀ (T : PacketTest F n b W),
            PacketTestControls X.extension.background X.boxRoom M p εm T →
            ChartTestRooms X.extension T →
            ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
              Hb.Ready T.path z.re → Hd.Ready T.path z.re →
              (X.poleRatio (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).Regular
                ((X.basePres (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).pointAt j.val (T.input z)) ∧
              poleRatioSector (X.poleInverseRadius (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2))
                ((X.poleRatio (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).value
                    ((X.basePres (X.charge l.val.2.2)
                      ((Finset.mem_filter.mp l.property).2)).pointAt j.val (T.input z))) ∧
              ∃ delta : ℝ, 0 < delta ∧
                (X.poleLattices (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2) j.val).Separated
                  ((X.poleRatio (X.charge l.val.2.2)
                    ((Finset.mem_filter.mp l.property).2)).value
                      ((X.basePres (X.charge l.val.2.2)
                        ((Finset.mem_filter.mp l.property).2)).pointAt j.val (T.input z))) delta ∧
                X.detuning (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2) j.val (T.input z) ≤ δlocal l * delta) := by
    intro l j
    by_cases hlead : X.lead < j
    · by_cases hnode : j ≤ X.binNode
      · let ν := X.charge l.val.2.2
        have hν : 0 ≤ ν := (Finset.mem_filter.mp l.property).2
        obtain ⟨Hb, hBc, hB⟩ :=
          X.pole_band ν hν j hlead hnode W (X.extra_sideWeight array R) M p εm
        obtain ⟨Hd, hDc, hD⟩ :=
          X.pole_detuning ν hν j hlead hnode W (X.extra_sideWeight array R) M p εm
            (δlocal l) (hδlocal l)
        refine ⟨Hb, Hd, hBc, hDc, ?_⟩
        intro _ _ T hpack hrooms sign z hz hreadyB hreadyD
        have hctrl := X.chartControlled_of_packet hpack
        have hroomsR := X.chartRooms_restrict hrooms
        obtain ⟨hreg, hsec⟩ := hB T hctrl sign z hz hreadyB hroomsR
        obtain ⟨delta, hdpos, hsep, hdet⟩ := hD T hctrl sign z hz hreadyD hroomsR
        exact ⟨hreg, hsec, ⟨delta, hdpos, hsep, hdet⟩⟩
      · exact ⟨⟨[]⟩, ⟨[]⟩, (fun e he => by simp at he), (fun e he => by simp at he),
          fun _ h => (hnode h).elim⟩
    · exact ⟨⟨[]⟩, ⟨[]⟩, (fun e he => by simp at he), (fun e he => by simp at he),
        fun h => (hlead h).elim⟩
  choose Hb Hd hBchart hDchart hpoleAt using hpolePack
  obtain ⟨Hc, hvalidC, hcentral⟩ := X.central_cover W (X.extra_sideWeight array R) M p εm
  let poleComps : {l : Bool × PacketLabel m // l ∈ L} → List (RateExpression m × ℝ) :=
    fun l => (List.finRange m).flatMap fun j => (Hb l j).comparisons ++ (Hd l j).comparisons
  let Hlabel : {l : Bool × PacketLabel m // l ∈ L} → RateThreshold m :=
    fun l => ⟨(Hlocal l).comparisons ++ poleComps l⟩
  let Hs : List (RateThreshold m) := Hc :: L.attach.toList.map Hlabel
  refine ⟨mergeCoverageThresholds Hs, ?_, ?_⟩
  · apply mergeCoverageThresholds_comparisons
    intro H' hH' e he
    rcases List.mem_cons.mp hH' with hH' | htail
    · subst H'
      exact hvalidC e he
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp htail
      have he' : e ∈ (Hlocal l).comparisons ++ poleComps l := by
        simpa [Hlabel, poleComps] using he
      rcases List.mem_append.mp he' with he' | he'
      · exact hvalidLocal l e he'
      · obtain ⟨j, _, hej⟩ := List.mem_flatMap.mp he'
        rcases List.mem_append.mp hej with hej | hej
        · exact hBchart l j e hej
        · exact hDchart l j e hej
  · intro T hcontrols hrooms
    have hT : ChartTestRooms X.extension T := hrooms
    obtain ⟨hM, hb, hp, hε⟩ := packetControls_geometry hcontrols
    apply ChartCovered.of_requests
    ·
      intro sign j α z hrequest hz hwin _
      have hready := hwin.2
      let label : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
      have hlabel : label ∈ requestedMainLabels W := mem_requestedMainLabels.mpr hrequest
      have hbox : T.ordinary.value z ∈ X.boxRoom := (hplanRoom T sign j z hz).1
      have hdomOrd : complexOrdinaryPart (T.input z) ∈ X.extension.domain := by
        rw [hinputOrd]
        have hdata : T.ordinary.value z ∈ X.data.ordinaryDomain := (X.boxRoom_sub hbox).1
        change T.ordinary.value z ∈ (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain at hdata
        simp only [MixedChartData.ordinaryDomain, MixedChartData.restrict,
          FlagOrdinaryExtension.restrict, Set.mem_inter_iff] at hdata
        exact hdata.1.1.1
      have hroot : label.2.1 = 0 ↔ j.val = 0 := by
        change j.castSucc = (0 : Fin (m + 1)) ↔ j.val = 0
        constructor
        · intro hz
          have hv := congrArg Fin.val hz
          simpa using hv
        · intro hz
          apply Fin.ext
          simpa using hz
      have hnotTerminal : label.2.1 ≠ Fin.last m := by simp [label]
      have hreadyLabel : ∀ l : {l : Bool × PacketLabel m // l ∈ L}, (Hlabel l).Ready T.path z.re := by
        intro l
        apply mergeCoverageThresholds_ready_mem
          (H := Hlabel l) (Hs := Hs)
        · have hmem : Hlabel l ∈ L.attach.toList.map Hlabel :=
            List.mem_map.mpr ⟨l, by simp, rfl⟩
          simpa [Hs] using List.mem_cons_of_mem Hc hmem
        · exact hready
      have hreadyLocal : ∀ l : {l : Bool × PacketLabel m // l ∈ L}, (Hlocal l).Ready T.path z.re := by
        intro l e he
        have hsub : e ∈ (Hlabel l).comparisons := by
          change e ∈ (Hlocal l).comparisons ++ poleComps l
          exact List.mem_append.mpr (Or.inl he)
        exact hreadyLabel l e hsub
      have poleReadyBand : ∀ (l : {l : Bool × PacketLabel m // l ∈ L}) (jb : Fin m),
          (Hb l jb).Ready T.path z.re := by
        intro l jb e he
        have hsub : e ∈ (Hlabel l).comparisons := by
          change e ∈ (Hlocal l).comparisons ++ poleComps l
          refine List.mem_append.mpr (Or.inr ?_)
          refine List.mem_flatMap.mpr ⟨jb, List.mem_finRange jb, ?_⟩
          exact List.mem_append.mpr (Or.inl he)
        exact hreadyLabel l e hsub
      have poleReadyDet : ∀ (l : {l : Bool × PacketLabel m // l ∈ L}) (jb : Fin m),
          (Hd l jb).Ready T.path z.re := by
        intro l jb e he
        have hsub : e ∈ (Hlabel l).comparisons := by
          change e ∈ (Hlocal l).comparisons ++ poleComps l
          refine List.mem_append.mpr (Or.inr ?_)
          refine List.mem_flatMap.mpr ⟨jb, List.mem_finRange jb, ?_⟩
          exact List.mem_append.mpr (Or.inr he)
        exact hreadyLabel l e hsub
      have hreadyC : Hc.Ready T.path z.re := by
        apply mergeCoverageThresholds_ready_mem (H := Hc) (Hs := Hs)
        · simpa [Hs] using List.mem_cons_self Hc (L.attach.toList.map Hlabel)
        · exact hready
      rcases X.label_cover array sign j α with hc | hw | hf | ha
      · have hle : j ≤ X.lead := by
          rcases hc with hzero | ⟨_, hj⟩
          · have hj0 : j = (⟨0, X.nodes_pos⟩ : Fin m) := by
              apply Fin.ext
              simpa using hzero
            subst j
            exact Fin.le_def.mpr (by simp)
          · exact hj
        have hcentralInput : T.input z ∈ X.centralDomain :=
          hcentral T.errorFromStart (fun sign j z hz => (hplanRoom T sign j z hz).1)
          hT hM hb hp (T.errorFromStart_error_le εm hε) sign j z hle hz hreadyC
        by_cases hj0 : j.val = 0
        · have hj : j = (⟨0, X.nodes_pos⟩ : Fin m) := by
            apply Fin.ext
            simpa using hj0
          have hrootTrue : j.castSucc = (0 : Fin (m + 1)) := by
            rw [hj]
            simp
          have hraw : (X.jet array).raw sign ⟨j.castSucc, α⟩ = X.centralLifted := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_pos hrootTrue]
          exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
            (flagBandLift T.path j) rfl (T.input z) hcentralInput
        · have hrootFalse : j.castSucc ≠ (0 : Fin (m + 1)) := castSucc_ne_zero hj0
          have hnotAbsent : ¬ labelAbsent (X.jet array).tree sign label.2 := by
            rcases hc with hzero | ⟨habsent, _⟩
            · exact (hj0 hzero).elim
            · exact habsent
          have hnotAbsRaw : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) := by
            change ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) at hnotAbsent
            exact hnotAbsent
          have hnotLastRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by simp
          have hleadRaw : (j.castSucc).val ≤ X.lead.val := Fin.le_def.mp hle
          have hleadPrefix : j.val ≤ X.lead.val := by simpa using hleadRaw
          have hrootFalseRaw : label.2.1 ≠ 0 := by simpa [label] using hrootFalse
          have hrawOuter : (X.jet array).raw sign ⟨j.castSucc, α⟩ =
              X.prefixRaw sign ⟨j.castSucc, α⟩ := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hrootFalseRaw, if_neg hnotAbsRaw, dif_neg hnotLastRaw]
          have hraw := hrawOuter.trans (prefixRaw_central_eq X sign
            (⟨j.castSucc, α⟩ : PacketLabel m) hleadRaw)
          exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
            (flagBandLift T.path j) rfl (T.input z) hcentralInput
      · by_cases hν : 0 ≤ X.charge α
        · have hL : label ∈ L := Finset.mem_filter.mpr ⟨hlabel, by simpa [label, MixedWeightedChart.charge] using hν⟩
          let l : {v : Bool × PacketLabel m // v ∈ L} := ⟨label, hL⟩
          have hargs := hargLocal l T hT hM hb hp hε sign j z hz (hreadyLocal l)
          have hbinPos : 0 < binModulus X.extension X.binNode (T.input z) := by
            change 0 < ‖flagScales X.extension (T.input z) X.binNode‖
            exact norm_pos_iff.mpr (flagScale_input_ne_zero X T z X.nodes_pos X.binNode)
          obtain ⟨q, hbin⟩ := exists_mem_binOpen hbinPos
          have hleadLocal : X.lead.val < j.val := Fin.lt_iff_val_lt_val.mp hw.2.2.1
          have hpole : j.val ≤ X.binNode.val →
              (X.poleRatio (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).Regular
                ((X.basePres (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).pointAt j.val (T.input z)) ∧
              poleRatioSector (X.poleInverseRadius (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2))
                ((X.poleRatio (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2)).value
                    ((X.basePres (X.charge l.val.2.2)
                      ((Finset.mem_filter.mp l.property).2)).pointAt j.val (T.input z))) ∧
              ∃ delta : ℝ, 0 < delta ∧
                (X.poleLattices (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2) j.val).Separated
                  ((X.poleRatio (X.charge l.val.2.2)
                    ((Finset.mem_filter.mp l.property).2)).value
                      ((X.basePres (X.charge l.val.2.2)
                        ((Finset.mem_filter.mp l.property).2)).pointAt j.val (T.input z))) delta ∧
                X.detuning (X.charge l.val.2.2)
                  ((Finset.mem_filter.mp l.property).2) j.val (T.input z) ≤ δlocal l * delta := by
            intro hnode
            exact hpoleAt l j (Fin.lt_iff_val_lt_val.mpr hleadLocal) (Fin.le_def.mpr hnode)
              T hcontrols hrooms sign z hz (poleReadyBand l j) (poleReadyDet l j)
          have hminus := hdomExtractLocal l (q - 1) j.val (T.input z) hleadLocal
            (by rw [hinputOrd]; exact hbox)
            ((binOpen_subset_binRange (by omega)) hbin) hpole hargs
          have hmiddle := hdomExtractLocal l q j.val (T.input z) hleadLocal
            (by rw [hinputOrd]; exact hbox)
            ((binOpen_subset_binRange (by omega)) hbin) hpole hargs
          have hplus := hdomExtractLocal l (q + 1) j.val (T.input z) hleadLocal
            (by rw [hinputOrd]; exact hbox)
            ((binOpen_subset_binRange (by omega)) hbin) hpole hargs
          have hminusEq : T.input z ∈ (X.rawPres (X.charge α) hν
              (bandStage X.binNode j.val) (q - 1)).extractDomain j.val := by
            simpa [label, MixedWeightedChart.charge] using hminus
          have hmiddleEq : T.input z ∈ (X.rawPres (X.charge α) hν
              (bandStage X.binNode j.val) q).extractDomain j.val := by
            simpa [label, MixedWeightedChart.charge] using hmiddle
          have hplusEq : T.input z ∈ (X.rawPres (X.charge α) hν
              (bandStage X.binNode j.val) (q + 1)).extractDomain j.val := by
            simpa [label, MixedWeightedChart.charge] using hplus
          have hweighted : T.input z ∈ X.weightedDomain (X.charge α) hν
              (bandStage X.binNode j.val) j.val := by
            rw [MixedWeightedChart.weightedDomain]
            refine Set.mem_iUnion.mpr ⟨q, ?_⟩
            change T.input z ∈
              (((X.binAnnulus q ∩ (X.rawPres (X.charge α) hν
                (bandStage X.binNode j.val) (q - 1)).extractDomain j.val) ∩
                (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val) ∩
                (X.rawPres (X.charge α) hν (bandStage X.binNode j.val) (q + 1)).extractDomain j.val)
            exact ⟨⟨⟨⟨hdomOrd, hbin⟩, hminusEq⟩, hmiddleEq⟩, hplusEq⟩
          have hnotAbsent : ¬ labelAbsent (X.jet array).tree sign label.2 := hw.2.1
          have hnotRoot : label.2.1 ≠ 0 := by simpa [label, hroot] using hw.1
          have hrootFalse : j.castSucc ≠ (0 : Fin (m + 1)) := castSucc_ne_zero hw.1
          have hlead : ¬ label.2.1.val ≤ X.lead.val := by
            exact not_le_of_gt (Fin.lt_iff_val_lt_val.mp hw.2.2.1)
          have hband : label.2.1.val < X.binLimit := by simpa [label] using hw.2.2.2
          have hnotAbsRaw : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) := by
            change ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) at hnotAbsent
            exact hnotAbsent
          have hnotLastRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by simp
          have hleadRaw : ¬ (j.castSucc).val ≤ X.lead.val := hlead
          have hbandRaw : (j.castSucc).val < X.binLimit := hband
          have hleadPrefix : ¬ j.val ≤ X.lead.val := by simpa using hleadRaw
          have hbandPrefix : j.val < X.binLimit := by simpa using hbandRaw
          have hchargePos : 0 ≤ X.charge (⟨j.castSucc, α⟩ : PacketLabel m).2 := by
            simpa [label] using hν
          have hchargePosRaw : 0 ≤ X.charge label.2.2 := by simpa [label] using hν
          have hrootRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hrootFalse
          have hrawOuter : (X.jet array).raw sign ⟨j.castSucc, α⟩ =
              X.prefixRaw sign ⟨j.castSucc, α⟩ := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hrootRaw, if_neg hnotAbsRaw, dif_neg hnotLastRaw]
          have hraw := hrawOuter.trans (prefixRaw_weighted_eq X sign
            (⟨j.castSucc, α⟩ : PacketLabel m) hleadRaw hchargePos hbandRaw)
          exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
            (flagBandLift T.path j) rfl (T.input z) (by simpa [smoothLifted] using hweighted)
        · have hnotAbsent : ¬ labelAbsent (X.jet array).tree sign label.2 := hw.2.1
          have hrootFalse : j.castSucc ≠ (0 : Fin (m + 1)) := castSucc_ne_zero hw.1
          have hnotAbsRaw : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) := by
            change ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) at hnotAbsent
            exact hnotAbsent
          have hnotLastRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by simp
          have hleadRaw : ¬ (j.castSucc).val ≤ X.lead.val :=
            not_le_of_gt (Fin.lt_iff_val_lt_val.mp hw.2.2.1)
          have hleadPrefix : ¬ j.val ≤ X.lead.val := by simpa using hleadRaw
          have hchargeNeg : ¬ 0 ≤ X.charge (⟨j.castSucc, α⟩ : PacketLabel m).2 := by
            simpa [label] using hν
          have hchargeNegRaw : ¬ 0 ≤ X.charge label.2.2 := by simpa [label] using hν
          have hrootRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hrootFalse
          have hrawOuter : (X.jet array).raw sign ⟨j.castSucc, α⟩ =
              X.prefixRaw sign ⟨j.castSucc, α⟩ := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hrootRaw, if_neg hnotAbsRaw, dif_neg hnotLastRaw]
          have hraw := hrawOuter.trans (prefixRaw_negative_eq X sign
            (⟨j.castSucc, α⟩ : PacketLabel m) hleadRaw hchargeNeg)
          exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
            (flagBandLift T.path j) rfl (T.input z)
            (by simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction])
      · by_cases hν : 0 ≤ X.charge α
        · have hL : label ∈ L := Finset.mem_filter.mpr ⟨hlabel, by simpa [label, MixedWeightedChart.charge] using hν⟩
          let l : {v : Bool × PacketLabel m // v ∈ L} := ⟨label, hL⟩
          have hargs := hargLocal l T hT hM hb hp hε sign j z hz (hreadyLocal l)
          have hfinal0 := hdomFinalLocal l j.val (T.input z)
            (by simpa [label] using hf.2.2.2)
            (by rw [hinputOrd]; exact hbox) hargs
          have hfinal : T.input z ∈ (X.rawPres (X.charge α) hν true
              (X.finalBin α)).extractDomain j.val := by
            simpa [label, MixedWeightedChart.charge] using hfinal0
          have hnotAbsent : ¬ labelAbsent (X.jet array).tree sign label.2 := hf.2.1
          have hrootFalse : j.castSucc ≠ (0 : Fin (m + 1)) := castSucc_ne_zero hf.1
          have hnotAbsRaw : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) := by
            change ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) at hnotAbsent
            exact hnotAbsent
          have hnotLastRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by simp
          have hleadRaw : ¬ (j.castSucc).val ≤ X.lead.val :=
            not_le_of_gt (Fin.lt_iff_val_lt_val.mp hf.2.2.1)
          have hleadPrefix : ¬ j.val ≤ X.lead.val := by simpa using hleadRaw
          have hbandRaw : X.binLimit ≤ (j.castSucc).val := by
            simpa [label] using hf.2.2.2
          have hchargePos : 0 ≤ X.charge (⟨j.castSucc, α⟩ : PacketLabel m).2 := by
            simpa [label] using hν
          have hchargePosRaw : 0 ≤ X.charge label.2.2 := by simpa [label] using hν
          have hbandFalseRaw : ¬ label.2.1.val < X.binLimit := not_lt_of_ge hbandRaw
          have hbandPrefix : ¬ j.val < X.binLimit := by simpa [label] using hf.2.2.2
          have hrootRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hrootFalse
          have hrawOuter : (X.jet array).raw sign ⟨j.castSucc, α⟩ =
              X.prefixRaw sign ⟨j.castSucc, α⟩ := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hrootRaw, if_neg hnotAbsRaw, dif_neg hnotLastRaw]
          have hraw := hrawOuter.trans (prefixRaw_final_eq X sign
            (⟨j.castSucc, α⟩ : PacketLabel m) hleadRaw hchargePos hbandFalseRaw)
          exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
            (flagBandLift T.path j) rfl (T.input z)
            (by simpa [ExactZeroCharts.holomorphicLiftedFunction] using hfinal)
        · have hnotAbsent : ¬ labelAbsent (X.jet array).tree sign label.2 := hf.2.1
          have hrootFalse : j.castSucc ≠ (0 : Fin (m + 1)) := castSucc_ne_zero hf.1
          have hnotAbsRaw : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              sign (⟨j.castSucc, α⟩ : PacketLabel m) := by
            simpa [MixedWeightedChart.jet, label] using hnotAbsent
          have hnotLastRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by simp
          have hleadRaw : ¬ (j.castSucc).val ≤ X.lead.val :=
            not_le_of_gt (Fin.lt_iff_val_lt_val.mp hf.2.2.1)
          have hleadPrefix : ¬ j.val ≤ X.lead.val := by simpa using hleadRaw
          have hchargeNeg : ¬ 0 ≤ X.charge (⟨j.castSucc, α⟩ : PacketLabel m).2 := by
            simpa [label] using hν
          have hchargeNegRaw : ¬ 0 ≤ X.charge label.2.2 := by simpa [label] using hν
          have hrootRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hrootFalse
          have hrawOuter : (X.jet array).raw sign ⟨j.castSucc, α⟩ =
              X.prefixRaw sign ⟨j.castSucc, α⟩ := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hrootRaw, if_neg hnotAbsRaw, dif_neg hnotLastRaw]
          have hraw := hrawOuter.trans (prefixRaw_negative_eq X sign
            (⟨j.castSucc, α⟩ : PacketLabel m) hleadRaw hchargeNeg)
          exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
            (flagBandLift T.path j) rfl (T.input z)
            (by simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction])
      · have hnotRoot : label.2.1 ≠ 0 := by simpa [label, hroot] using ha.1
        have hrootFalse : j.castSucc ≠ (0 : Fin (m + 1)) := castSucc_ne_zero ha.1
        have habs : labelAbsent (X.jet array).tree sign label.2 := by
          simpa [label] using ha.2
        have habsRaw : labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
            sign (⟨j.castSucc, α⟩ : PacketLabel m) := by
          change labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
            sign (⟨j.castSucc, α⟩ : PacketLabel m) at habs
          exact habs
        have hrootRaw : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := hrootFalse
        have hraw : (X.jet array).raw sign ⟨j.castSucc, α⟩ = zeroLifted (FlagLift F) (n + k) := by
          dsimp only [MixedWeightedChart.jet, mixedRaw]
          rw [if_neg hrootRaw, if_pos habsRaw]
        exact liftedFunction_cover_transport hraw (flagBandLift T.path j)
          (flagBandLift T.path j) rfl (T.input z)
          (by simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction])
    · intro u hu huLast z hz hwin _ _ _
      have hready := hwin.2
      have hordinary := (hplanRoom T u.sign u.owner z hz).2.1
      simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter] at hordinary
      have hcoeffRoom := hordinary.1 u hu
      rw [dite_eq_left huLast] at hcoeffRoom
      have hcoeff : T.ordinary.value z ∈
          ((X.jet array).toPacketAtlas.coefficient u.sign
            (leafExponent u.label huLast)).domain :=
        (connectedComponentIn_subset _ _ hcoeffRoom).1
      have hnotRoot : u.label.1 ≠ 0 := by
        intro hzero
        have hvalLast := congrArg Fin.val huLast
        have hvalZero := congrArg Fin.val hzero
        have hvalLast' : u.label.1.val = m := by simpa using hvalLast
        rw [hvalLast'] at hvalZero
        exact (Nat.ne_of_gt X.nodes_pos) hvalZero
      · by_cases habs : labelAbsent (X.jet array).tree u.sign u.label
        · have habsRaw : labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              u.sign u.label := by
            change labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              u.sign u.label at habs
            exact habs
          have hraw : (X.jet array).raw u.sign u.label = zeroLifted (FlagLift F) (n + k) := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hnotRoot, if_pos habsRaw]
          exact liftedFunction_cover_transport hraw (some T.path) (some T.path)
            rfl (T.input z) (by simp [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction])
        · have habsRaw : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              u.sign u.label := by
            change ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite)
              u.sign u.label at habs
            exact habs
          let coefficientLift : LiftedFunction (FlagLift F) (n + k) :=
            ordinaryCoefficientLift
              ((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label huLast))
              (FlagLift F)
          have hraw : (X.jet array).raw u.sign u.label =
              coefficientLift := by
            dsimp only [MixedWeightedChart.jet, mixedRaw]
            rw [if_neg hnotRoot, if_neg habsRaw, dif_pos huLast]
            rfl
          have htag : coefficientLift.tag (some T.path) = some T.path := by
            simp [coefficientLift, ordinaryCoefficientLift,
              ExactZeroCharts.holomorphicLiftedFunction]
          have hdom : T.input z ∈ coefficientLift.domain (some T.path) := by
            simpa [coefficientLift, ordinaryCoefficientLift,
              ExactZeroCharts.holomorphicLiftedFunction, hinputOrd T z] using hcoeff
          exact liftedFunction_cover_transport hraw (some T.path) (some T.path)
            htag (T.input z) hdom

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.MixedWeightedChart.controlledCoverage
