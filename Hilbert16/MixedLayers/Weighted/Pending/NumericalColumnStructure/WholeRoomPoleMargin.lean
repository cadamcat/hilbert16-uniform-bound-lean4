import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.FringeHeight
import Hilbert16.MixedLayers.Weighted.Pending.LogSpeedScale
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Whole-room meromorphic pole margins on weighted chart overlays

On the whole room domain of a meromorphic band `lead < j ≤ binNode`, a point at or below the side
obtains its lattice separation margin from `pole_angular` (paying the entering exceptional constant
only outside the fringe), while a point above the side has imaginary height strictly larger than
the side point `atHeight sign z.re (side z.re) ∈ fringe`, so `ratio_shape`, `bandScale_phase`,
`fringe_height_lower` and `log_rate_le_scale` bound `log delta⁻¹` affinely in the band scale
without any entering exceptional constant.

Source: `08-mixed.tex:129–140,579–613`; `02-flags.tex:581–634`; `03-separation.tex:149–204`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Chart rooms of a test are chart rooms of its weakening: the weakened rooms are the rooms cut
at the later backstep cut, with the same shape functions. -/
private lemma wholeRoom_chartTestRooms_weaken {R O : PacketRequest m n k b}
    {E : FlagChartExtension D} {T : PacketTest F n b O} (h : R.Refines O)
    (hT : ChartTestRooms E T) : ChartTestRooms E (T.weaken h) := by
  have hstart : ∀ sign j u, ((T.weaken h).geometry.room sign j).start < u →
      (T.geometry.room sign j).start < u := by
    intro sign j u hu
    rw [T.geometry.common_start sign j]
    exact lt_of_le_of_lt (T.commonStart_le_weakenCut h) hu
  exact ⟨fun sign j z hz l => hT.1 sign j z (T.weaken_domain_subset h hz) l,
    fun sign j u hu => hT.2.1 sign j u (hstart sign j u hu), hT.2.2.1,
    fun sign j hj u hu => hT.2.2.2 sign j hj u (hstart sign j u hu)⟩

private lemma wholeRoom_chartComparison_covered {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R' ι) {e : RateExpression m × ℝ} (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, hj.trans hte.symm⟩

private lemma wholeRoom_side_mem_fringe {sign : Bool} (B : BandRoom sign) {u : ℝ}
    (hu : B.start < u) :
    atHeight sign u (B.side u) ∈ B.fringe ∧ 0 < B.side u ∧
      |(atHeight sign u (B.side u)).im| = B.side u := by
  have hsmall := B.collar_small u hu
  have hcol := B.collar_positive u hu
  have hsw := B.side_positive u hu
  have hord := B.ordered u hu
  have hsidePos : 0 < B.side u := by linarith [hsmall.1, hcol, hsw, hord.2.1]
  have hre : (atHeight sign u (B.side u)).re = u := by simp [atHeight]
  have hsh : signedHeight sign (atHeight sign u (B.side u)) = B.side u := by
    cases sign <;> simp [signedHeight, atHeight, lateralSign]
  have hdom : atHeight sign u (B.side u) ∈ B.domain := by
    refine ⟨by rw [hre]; exact hu, ?_, ?_⟩
    · rw [hre, hsh]; linarith [hord.1, hcol, hsw, hord.2.1]
    · rw [hre, hsh]; linarith [hsw, hord.2.2]
  have hfr : atHeight sign u (B.side u) ∈ B.fringe := by
    refine ⟨hdom, ?_, ?_⟩
    · rw [hre, hsh]; linarith [hcol, hsw, hord.2.1]
    · rw [hre, hsh]
  have him : |(atHeight sign u (B.side u)).im| = B.side u := by
    have him0 : (atHeight sign u (B.side u)).im = lateralSign sign * B.side u := by
      simp [atHeight]
    have hlat : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
    rw [him0, abs_mul, hlat, one_mul, abs_of_pos hsidePos]
  exact ⟨hfr, hsidePos, him⟩

private lemma wholeRoom_abs_im_eq_signedHeight {sign : Bool} {z : ℂ}
    (hpos : 0 < signedHeight sign z) : |z.im| = signedHeight sign z := by
  cases sign with
  | false =>
    have hneg : z.im < 0 := by simpa [signedHeight, lateralSign] using hpos
    simpa [signedHeight, lateralSign] using abs_of_neg hneg
  | true =>
    have hp : 0 < z.im := by simpa [signedHeight, lateralSign] using hpos
    simpa [signedHeight, lateralSign] using abs_of_pos hp

/-- Whole-room meromorphic pole regularity, sector membership and lattice separation on a weighted
chart frame overlay, under a common scale-and-guarded-entering allowance `V ≥ 0`.
Source: `08-mixed.tex:129–140,579–613`; `02-flags.tex:581–634`; `03-separation.tex:149–204`. -/
theorem MixedWeightedChart.overlay_meromorphic_poleMargin (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (j : Fin m) (hlead : X.lead < j) (hmerom : j ≤ X.binNode)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ (Ka : ℝ) (H : RateThreshold m), 0 ≤ Ka ∧
      (∀ e ∈ H.comparisons,
        ∃ t ∈ (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).threshold.comparisons,
          e.1 = t.1) ∧
      ∀ i sign z (V : ℝ), 0 ≤ V →
        z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
          sign j).domain →
        H.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path z.re →
        |((((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.determination
            sign j).scale j z).re| ≤ V →
        (z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
            sign j).belowSide →
          z ∉ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
            sign j).fringe →
          ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.enteringExceptional
            j ≤ V) →
        (X.poleRatio ν hν).Regular
          ((X.basePres ν hν).pointAt j.val
            (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input z)) ∧
        poleRatioSector (X.poleInverseRadius ν hν)
          ((X.poleRatio ν hν).value
            ((X.basePres ν hν).pointAt j.val
              (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input z))) ∧
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
          (X.poleLattices ν hν j.val).Separated
            ((X.poleRatio ν hν).value
              ((X.basePres ν hν).pointAt j.val
                (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input z)))
            delta ∧
          Real.log delta⁻¹ ≤ Ka * V + Ka := by
  let P := (X.plan array R).working.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  have hsideW : 2 + X.extraWeight ≤ P.minimumSideWeight := (X.overlay_room_controls array hO).1
  obtain ⟨M, pw, εm, hctrl⟩ := X.overlay_chartControlled_of_evaluation array hO T Ev
  obtain ⟨Hband, hHband, hband⟩ := X.pole_band ν hν j hlead hmerom P hsideW M pw εm
  obtain ⟨Ka₁, Hang, hKa₁, hHang, hang⟩ := X.pole_angular ν hν j hlead hmerom P hsideW M pw εm
  obtain ⟨c₁, hc₁, hshape⟩ := X.ratio_shape ν hν j hlead hmerom
  obtain ⟨HV, hHV, hV⟩ := hshape P hsideW M pw εm (1 / 16) (by norm_num)
  obtain ⟨H1, hH1, h1⟩ := bandScale_phase j X.binNode hmerom P M pw εm 1
  obtain ⟨H3, hH3, h3⟩ := fringe_height_lower j P M pw εm
  obtain ⟨H4, hH4, h4⟩ := log_rate_le_scale j P M pw εm 1 one_pos
  let L := X.poleLattices ν hν j.val
  let A₀ : ℝ := (1 + ∑ l, (L.multiple l)⁻¹)⁻¹ * (c₁ / (2 * Real.pi))
  have hsum : 0 ≤ ∑ l, (L.multiple l)⁻¹ :=
    Finset.sum_nonneg fun l _ => (inv_pos.mpr (L.multiple_positive l)).le
  have hA₀ : 0 < A₀ := by
    dsimp [A₀]
    have := Real.pi_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Ka : ℝ := max (2 * Ka₁ + 1) (|Real.log A₀| + Real.log 2)
  have hKa : 0 ≤ Ka := le_trans (by positivity) (le_max_left _ _)
  let H := thresholdJoin Hband (thresholdJoin Hang
    (thresholdJoin HV (thresholdJoin H1 (thresholdJoin H3 H4))))
  have hHchart : ∀ e ∈ H.comparisons, ChartComparison e :=
    thresholdJoin_comparisons hHband (thresholdJoin_comparisons hHang
      (thresholdJoin_comparisons hHV (thresholdJoin_comparisons hH1
        (thresholdJoin_comparisons hH3 hH4))))
  refine ⟨Ka, H, hKa, fun e he => wholeRoom_chartComparison_covered Tf (hHchart e he), ?_⟩
  intro i sign z V hV0 hz hready hscaleRe henter
  let Te := Tf.test i
  have hroomsF : ChartTestRooms X.extension Te :=
    wholeRoom_chartTestRooms_weaken (PacketRequest.frameOverlay_refines_right hO) (hrooms i)
  have hctrlF := hctrl i
  simp only [H, ready_thresholdJoin] at hready
  obtain ⟨rband, rang, rV, r1, r3, r4⟩ := hready
  obtain ⟨hreg, hsec⟩ := hband Te hctrlF sign z hz rband hroomsF
  have hReLe : ((Te.geometry.determination sign j).scale j z).re ≤ V :=
    (le_abs_self _).trans hscaleRe
  refine ⟨hreg, hsec, ?_⟩
  by_cases hzbs : z ∈ (Te.geometry.room sign j).belowSide
  · obtain ⟨delta, hδ0, hδ1, hsep, hlogE, hlogFr⟩ := hang Te hctrlF sign z hz rang hroomsF
    refine ⟨delta, hδ0, hδ1, hsep, ?_⟩
    have hKa2 : 2 * Ka₁ ≤ Ka := by
      have := le_max_left (2 * Ka₁ + 1) (|Real.log A₀| + Real.log 2)
      linarith
    by_cases hzfr : z ∈ (Te.geometry.room sign j).fringe
    · have h1le : Ka₁ * ((Te.geometry.determination sign j).scale j z).re ≤ (2 * Ka₁) * V := by
        calc Ka₁ * ((Te.geometry.determination sign j).scale j z).re
            ≤ Ka₁ * V := mul_le_mul_of_nonneg_left hReLe hKa₁
          _ ≤ (2 * Ka₁) * V := mul_le_mul_of_nonneg_right (by linarith) hV0
      exact (hlogFr hzfr).trans (h1le.trans
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hKa2 hV0) hKa))
    · have hentV : Te.path.enteringExceptional j ≤ V := henter hzbs hzfr
      have h2le : Ka₁ * ((Te.geometry.determination sign j).scale j z).re +
          Ka₁ * Te.path.enteringExceptional j ≤ (2 * Ka₁) * V := by
        have ha := mul_le_mul_of_nonneg_left hReLe hKa₁
        have hb := mul_le_mul_of_nonneg_left hentV hKa₁
        linarith
      exact hlogE.trans (h2le.trans
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hKa2 hV0) hKa))
  · have hnotle : ¬ signedHeight sign z ≤ (Te.geometry.room sign j).side z.re :=
      fun hle => hzbs ⟨hz, hle⟩
    have hsideLt : (Te.geometry.room sign j).side z.re < signedHeight sign z := lt_of_not_ge hnotle
    obtain ⟨hwfr, hsidePos, hwim⟩ := wholeRoom_side_mem_fringe (Te.geometry.room sign j) hz.1
    have hzim : |z.im| = signedHeight sign z :=
      wholeRoom_abs_im_eq_signedHeight (hsidePos.trans hsideLt)
    have htc := hctrlF.testControls
    have hwre : (atHeight sign z.re ((Te.geometry.room sign j).side z.re)).re = z.re := by
      simp [atHeight]
    have hfh := h3 Te htc sign _ hwfr (hwre.symm ▸ r3)
    rw [hwre, hwim] at hfh
    have hratejPos : 0 < Te.path.rate j z.re :=
      Te.geometry.rates_positive sign j z.re hz.1
    have hzimRate : 1 ≤ 2 * |z.im| * Te.path.rate j z.re := by
      rw [hzim]
      exact hfh.trans (mul_le_mul_of_nonneg_right (by linarith) hratejPos.le)
    obtain ⟨hZre, hratek, hZarg⟩ := h1 Te htc sign z hz r1
    obtain ⟨U, hUeq, hU1, -, hUarg⟩ := hV Te hctrlF sign z hz rV hroomsF
    have hsc := flagScales_input_eq_scale X.extension Te hz (hctrlF.2.1 sign j z hz) X.binNode
    change (X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (Te.input z)) =
      flagScales X.extension (Te.input z) X.binNode * U at hUeq
    rw [hsc] at hUeq
    set Z := (Te.geometry.determination sign j).scale X.binNode z
    set φ := |z.im| * Te.path.rate X.binNode z.re
    have hφ0 : 0 ≤ φ := mul_nonneg (abs_nonneg _) (by linarith)
    have hZ1 : 1 ≤ ‖Z‖ := hZre.trans (Complex.re_le_norm Z)
    have hUarg' : |Complex.arg U| ≤ φ / 16 := by dsimp [φ]; linarith
    have himLow : c₁ * (φ / (2 * Real.pi)) ≤
        |((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (Te.input z))).im| := by
      rw [hUeq]
      exact im_mul_lower hZ1 (by linarith) hU1 hc₁.le hφ0 hZarg hUarg'
    have hAφ : A₀ * φ ≤ (1 + ∑ l, (L.multiple l)⁻¹)⁻¹ *
        |((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (Te.input z))).im| := by
      have hp : 0 ≤ (1 + ∑ l, (L.multiple l)⁻¹)⁻¹ := by positivity
      calc A₀ * φ = (1 + ∑ l, (L.multiple l)⁻¹)⁻¹ * (c₁ * (φ / (2 * Real.pi))) := by
            dsimp [A₀]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left himLow hp
    have hφRate : 1 ≤ 2 * φ * Te.path.rate j z.re := by
      have hzimφ : |z.im| ≤ φ := le_mul_of_one_le_right (abs_nonneg _) hratek
      exact hzimRate.trans (mul_le_mul_of_nonneg_right (by linarith) hratejPos.le)
    have hφPos : 0 < φ := by
      by_contra hnp
      push_neg at hnp
      nlinarith [hratejPos]
    let delta := min 1 (A₀ * φ)
    refine ⟨delta, lt_min one_pos (mul_pos hA₀ hφPos), min_le_left _ _,
      L.separated_of_im _ _ ((min_le_right _ _).trans hAφ), ?_⟩
    have hlogδ := log_inv_min_le hA₀ hratejPos hφRate
    have hlogRate := h4 Te htc sign z hz r4
    have h1Ka : 1 ≤ Ka := by
      have := le_max_left (2 * Ka₁ + 1) (|Real.log A₀| + Real.log 2)
      linarith
    have hlogKa : |Real.log A₀| + Real.log 2 ≤ Ka := le_max_right _ _
    have hVKa : 1 * V ≤ Ka * V := mul_le_mul_of_nonneg_right h1Ka hV0
    linarith

end Hilbert16.MixedLayers
