import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RateTransport
import Hilbert16.Separation.RectangleEarlyCutoffCosts
import Hilbert16.Separation.RectangleJoinCosts
import Hilbert16.Separation.RectangleLargeReferenceCosts
import Hilbert16.Separation.RectangleLaterCutoffLogs
import Hilbert16.Separation.RectanglePayment
import Hilbert16.Separation.RectangleSmallReferenceCosts
import Hilbert16.Separation.RectangleSourceCosts
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SmallReferenceTaylor
import Hilbert16.Separation.SourceGeometry
import Hilbert16.Separation.StripWeight
/-! # Rectangle source costs with the constants and slope cutoffs displayed

The source cost bound of the preceding tube rectangles and the amplitude of the paid sources, with the cost constant
(`rectangleSourceCost`), the amplitude (`rectangleAmplitude`) and the slope cutoffs displayed. They read the source
precision, a common lower bound `elow` of the angles (through the owning cosine of the inner sources,
`innerCosineConstant`), the tolerance and the width; no constant of the members' geometries.
Source: `03-separation.tex:959–1058`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The slope cutoff of the band phases on the tube. -/
noncomputable def bandRetainedSlope (W θ : ℝ) : ℝ := max 1 (max (64 * W) (4 * W / θ))

/-- The owning cosine constant of the inner sources for angles at least `e`. -/
noncomputable def innerCosineConstant (e : ℝ) : ℝ := min (e / 2 / 8) (1 / 2)

/-- The cost constant of the small-reference cutoff sources. -/
noncomputable def smallReferenceCost (σ e : ℝ) : ℝ :=
  σ * (min (innerCosineConstant e) 1 / 2) * Real.exp (-(1 / 4 : ℝ))

/-- The cost constant of every active source on the preceding tube. -/
noncomputable def rectangleSourceCost (σ e ε : ℝ) : ℝ :=
  min (σ * Real.exp (-ε)) (min 1 (smallReferenceCost σ e * Real.exp (-ε)))

/-- The amplitude of the paid rectangle sources. -/
noncomputable def rectangleAmplitude (σ e ε : ℝ) : ℝ :=
  σ * rectangleSourceCost σ e ε / Real.exp (1 + (1 : ℝ) / 4 * (2 + 0 + ε))

/-- The slope cutoff of the source cost bound. -/
noncomputable def sourceCostSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max (admissibleTubeSlope m W ε) (max (admissibleTubeSlope m W ε)
    (max (max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε))
      (max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε))))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 400000 in
theorem inner_source_owning_cosine_ge_half_on_collar' {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u v : ℝ} (hu : (geometry.room sign j).start < u)
    (hroom : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hheight : 0 ≤ v)
    (htop : v < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herr : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2)) :
    geometry.epsilon j / (2 * P.rate j u) ≤
      Real.cos (((geometry.determination sign j).logarithm j
        (atHeight sign u v)).im) := by
  have hrate := geometry.rates_positive sign j u hu
  by_cases hbelow : v ≤ (geometry.room sign j).good u
  · have hcos := cosine_ge_good_of_below geometry hroom (le_rfl)
      (by simpa only [signedHeight_atHeight] using hheight)
      (by simpa only [signedHeight_atHeight, atHeight_re] using hbelow)
      (by simpa only [atHeight_re] using lt_of_le_of_lt herr (by norm_num))
    have hhalf : geometry.epsilon j / (2 * P.rate j u) ≤
        geometry.epsilon j / P.rate j u := by
      apply div_le_div_of_nonneg_left (geometry.epsilon_positive j).le hrate
      nlinarith
    have hcosU : geometry.epsilon j / P.rate j u ≤
        Real.cos (((geometry.determination sign j).logarithm j
          (atHeight sign u v)).im) := by
      simpa only [atHeight_re] using hcos
    exact hhalf.trans hcosU
  · have hgood : (geometry.room sign j).good u ≤ v := le_of_not_ge hbelow
    let good := (geometry.room sign j).good u
    let phase := signedPhase geometry sign j j u
    have hgoodMem := good_height_mem_band (geometry.room sign j) hu
    have hroomData := (atHeight_mem_band_iff _ _ _).mp hroom
    have hgoodData := (atHeight_mem_band_iff _ _ _).mp hgoodMem
    have hstrict : v < (geometry.room sign j).upper u := hroomData.2.2
    have hmono := (signedPhase_strictMonoOn geometry hu (le_rfl)
      (lt_of_le_of_lt herr (by norm_num))).monotoneOn
    have hphaseMono : phase good ≤ phase v := hmono hgoodData.2 hroomData.2 hgood
    have hinc := signedPhase_increment_le geometry hu (le_rfl)
      (t₁ := good) (t₂ := v) hgoodData.2.1 hgood hstrict
    have hdelta : 0 ≤ v - good := by dsimp only [good]; linarith
    have hdeltaBound : v - good ≤ (geometry.room sign j).collarWidth u := by
      dsimp only [good]
      linarith
    have hincBound : phase v - phase good ≤
        (3 / 2) * P.rate j u * (v - good) := by
      have hcoef : 1 + geometry.error.value u ≤ (3 : ℝ) / 2 := by linarith
      have hcoefRate : (1 + geometry.error.value u) * P.rate j u ≤
          (3 / 2) * P.rate j u :=
        mul_le_mul_of_nonneg_right hcoef hrate.le
      exact hinc.trans (mul_le_mul_of_nonneg_right hcoefRate hdelta)
    have hincSmall : phase v - phase good ≤
        (3 / 8) * (geometry.epsilon j / P.rate j u) := by
      have h1 := mul_le_mul_of_nonneg_left hdeltaBound
        (show 0 ≤ (3 / 2) * P.rate j u by positivity)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hcollar
        (show 0 ≤ (3 / 2) * P.rate j u by positivity))
      have h3 : (3 / 2) * P.rate j u *
          (geometry.epsilon j / (4 * P.rate j u ^ 2)) =
            (3 / 8) * (geometry.epsilon j / P.rate j u) := by
        field_simp
        ring
      rw [h3] at h2
      exact hincBound.trans h2
    have hgoodCos : Real.cos (phase good) =
        geometry.epsilon j / P.rate j u := by
      have h := geometry.good_equation sign j u hu
      cases sign <;> simpa [phase, signedPhase, lateralSign, good] using h
    have hcosDiff := Real.abs_cos_sub_cos_le (phase v) (phase good)
    have hcosLower : geometry.epsilon j / P.rate j u -
        Real.cos (phase v) ≤ phase v - phase good := by
      have habs : |phase v - phase good| = phase v - phase good :=
        abs_of_nonneg (by linarith [hphaseMono])
      have hcosDiff' : |Real.cos (phase good) - Real.cos (phase v)| ≤
          phase v - phase good := by
        calc
          _ = |Real.cos (phase v) - Real.cos (phase good)| := by rw [abs_sub_comm]
          _ ≤ |phase v - phase good| := hcosDiff
          _ = phase v - phase good := habs
      rw [← hgoodCos]
      exact (le_abs_self (Real.cos (phase good) - Real.cos (phase v))).trans hcosDiff'
    have hcosPhase : geometry.epsilon j / (2 * P.rate j u) ≤ Real.cos (phase v) := by
      have htarget : geometry.epsilon j / (2 * P.rate j u) =
          (geometry.epsilon j / P.rate j u) / 2 := by ring
      rw [htarget]
      linarith [hcosLower, hincSmall]
    have hcosEq : Real.cos (phase v) =
        Real.cos (((geometry.determination sign j).logarithm j
          (atHeight sign u v)).im) := by
      cases sign <;> simp [phase, signedPhase, lateralSign, Real.cos_neg]
    simpa only [hcosEq] using hcosPhase

set_option maxHeartbeats 1000000 in
theorem exists_inner_source_cosine_threshold_of_collar_displayed (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G)
    (e : ℝ) (he : 0 < e) (hepsilon : ∀ i j, e ≤ (A.test i).geometry.epsilon j) :
    ∃ c : ℝ, c = innerCosineConstant e ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (l : Fin m) (z : ℂ),
        (G.packet i sign).sourceBand q < p → (G.packet i sign).sourceBand q ≤ l →
        z ∈ coupledDomain (A.test i).geometry sign p →
        far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
        c / (A.test i).path.rate l z.re ≤
          Real.cos ((((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm l z).im) := by
  by_cases hp : 0 < p.val
  · obtain ⟨control, hcombined, hcontrol⟩ := exists_coupled_threshold_error_and_height
      (combineCoupledFarThreshold base Q.far) (show (0 : ℝ) < 1 / 2 by norm_num)
    let c₀ := e / 2
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    let far := enlargeCoupledFarThreshold control 1
    refine ⟨min (c₀ / 8) (1 / 2), rfl, lt_min (by positivity) (by norm_num), far,
      ?_, ?_⟩
    · intro i u h
      exact (combineCoupledFarThreshold_ready
        (hcombined i u (raiseComparisonThreshold_ready_base h))).1
    · intro i sign q l z hjp hjl hz hready hactive
      let j := (G.packet i sign).sourceBand q
      let P := (A.test i).path
      let geometry := (A.test i).geometry
      have hband := (G.packet i sign).source_in_band q hactive
      have hstart := geometry.commonStart_lt_of_mem_room hband
      have hreadyControl := raiseComparisonThreshold_ready_base hready
      have hreadyCombined := hcombined i z.re hreadyControl
      have hreadyQ := (combineCoupledFarThreshold_ready hreadyCombined).2
      have herror := (hcontrol i z.re hreadyControl hstart).1
      have hjpos : 0 < j.val := by
        cases hmech : ((G.packet i sign).source q).mechanism with
        | cutoff rule r hrj hr hbefore cosineNode hlater => exact Nat.zero_le r.val |>.trans_lt hrj
        | join r hrj => exact Nat.zero_le r.val |>.trans_lt hrj
      have hheight := (signedHeight_positive_of_nonroot geometry hjpos hband).le
      have htop := Q.source_owned i sign q z hjp hz hactive
      have hcollar := Q.collar_upper hp i sign j z.re hband.1
      rw [← Q.epsilon_fixed i j] at hcollar
      have hroomAt : atHeight sign z.re (signedHeight sign z) ∈ (geometry.room sign j).domain := by
        simpa only [atHeight_signedHeight] using hband
      have hownAt := inner_source_owning_cosine_ge_half_on_collar' geometry hband.1 hroomAt
        hheight htop herror hcollar
      have hown : geometry.epsilon j / (2 * P.rate j z.re) ≤
          Real.cos (((geometry.determination sign j).logarithm j z).im) := by
        simpa only [atHeight_signedHeight] using hownAt
      have hratej := geometry.rates_positive sign j z.re hband.1
      have hownCommon : c₀ / P.rate j z.re ≤
          Real.cos (((geometry.determination sign j).logarithm j z).im) := by
        calc
          _ = e / (2 * P.rate j z.re) := by dsimp [c₀]; ring
          _ ≤ geometry.epsilon j / (2 * P.rate j z.re) :=
            div_le_div_of_nonneg_right (hepsilon i j) (by positivity)
          _ ≤ _ := hown
      have hrateOne : 1 ≤ P.rate l z.re := by
        obtain ⟨t, ht, hexpr⟩ := A.speed_comparisons l
        have h := raiseComparisonThreshold_level hready ht
        rw [hexpr] at h
        exact h
      exact retained_cosine_ge_reciprocal_rate_of_owning_bound geometry hband hjl
        hheight herror hc₀ hrateOne hownCommon
  · have hpzero : p.val = 0 := by omega
    refine ⟨innerCosineConstant e, rfl, lt_min (by positivity) (by norm_num), base, fun _ _ h => h, ?_⟩
    intro i sign q l z hjp hjl hz hready hactive
    change ((G.packet i sign).sourceBand q).val < p.val at hjp
    omega

/-- One numerical threshold and slope cutoff make every original retained
phase as small as prescribed throughout the whole preceding tube. -/
theorem exists_band_retained_tube_phase_threshold_displayed (base : CoupledFarThreshold G)
    {W θ : ℝ} (hW : 0 < W) (hθ : 0 < θ) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = bandRetainedSlope W θ ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r : Fin m) (z : ℂ), j ≤ p → p ≤ r →
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        |(((A.test i).geometry.determination sign j).logarithm r z).im| ≤ θ := by
  obtain ⟨far, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  let M : ℝ := max 1 (max (64 * W) (4 * W / θ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM64 : 64 * W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 4 * W / θ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, rfl, (mul_pos (by norm_num : (0 : ℝ) < 64) hW).trans_le hM64,
    hM64, hbase, ?_⟩
  intro i sign hp j r z hjp hpr hz hready hslope hheight
  have herror := (hgeometry i z.re hready
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)).1
  have hphase := band_retained_phase_le_on_preceding_tube hp hjp hpr hz herror hheight
  have hden : 0 < 1 + precedingSlope (A.test i).path p hp z.re := by
    linarith only [hM1, hslope]
  apply hphase.trans
  apply (div_le_iff₀ hden).mpr
  have hpay := (div_le_iff₀ hθ).mp hMpay
  have hmono := mul_le_mul_of_nonneg_right hslope hθ.le
  nlinarith only [hpay, hmono, hθ]

/-- Original dependent cutoff logarithms with a later first positive child
retain a common positive fraction of their real reference values. -/
theorem exists_later_child_log_reference_threshold_displayed (base : CoupledFarThreshold G)
    {W : ℝ} (hW : 0 < W) :
    ∃ c : ℝ, 0 < c ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = bandRetainedSlope W 1 ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (j r child : Fin m) (z : ℂ),
        j ≤ p → p ≤ child → r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        c * (A.test i).path.referenceLog r z.re ≤
          (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨δ, hδ, htolerance⟩ := exists_coefficient_tail_tolerance F.coefficient
  let S : ℝ := ∑ r, ∑ l, |F.coefficient r l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let c := a * Real.exp (-1) / (8 * (1 + S))
  have hc : 0 < c := div_pos (mul_pos ha (Real.exp_pos _)) (by positivity)
  let H : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  let level := max 1 (max (2 - Real.log (δ / 2)) ((H + 2 * c * A.commonBound) / c))
  let reference := enlargeCoupledFarThreshold base level
  obtain ⟨geometry, hreferenceReady, hgeometryData⟩ :=
    exists_coupled_threshold_error_and_height reference zero_lt_one
  obtain ⟨far, M, hMEq, hM, hM64, hgeometryReady, hphase⟩ :=
    exists_band_retained_tube_phase_threshold_displayed geometry hW zero_lt_one
  refine ⟨c, hc, far, M, hMEq, hM, hM64,
    fun i u h => raiseComparisonThreshold_ready_base
      (hreferenceReady i u (hgeometryReady i u h)), ?_⟩
  intro i sign hp j r child z hjp hpchild hr hpositive hbefore hz hready hslope hheight
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let x : Fin m → ℝ := fun l => (D.scale l z).re
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hgeometryCenter := hgeometryReady i z.re hready
  have hreferenceCenter := hreferenceReady i z.re hgeometryCenter
  have hlogfloor (l : Fin m) : level ≤ P.referenceLog l z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hreferenceCenter he
    rwa [hexpr] at h
  have horder := referenceLog_antitone_of_enlarged_ready base
    (zero_le_one.trans (le_max_left _ _)) hreferenceCenter
  have hgeometry : (A.test i).geometry.error.value z.re ≤ 1 ∧ |z.im| ≤ 1 := by
    have hdata := hgeometryData i z.re hgeometryCenter
      ((A.test i).geometry.commonStart_lt_of_mem_room hz)
    exact ⟨hdata.1, hdata.2 sign j z rfl hz⟩
  have hchildphase := hphase i sign hp j child z hjp hpchild hz hready hslope hheight
  have hleading := band_scale_re_ge_of_unit_phase (hjp.trans hpchild) hz hgeometry.1 hchildphase
  have hx (l : Fin m) (hcl : child ≤ l) : 0 ≤ x l := by
    have hbuf := (A.test i).geometry.retained_buffer sign j l z ((hjp.trans hpchild).trans hcl) hz
    have hf := (A.test i).geometry.reference_positive sign j l z.re hz.1
    exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hbuf
  have htail (l : Fin m) (hcl : child < l) : x l ≤ δ * x child := by
    have hgap : 2 - Real.log (δ / 2) ≤ P.referenceLog child z.re - P.referenceLog l z.re := by
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hcl
      have h := raiseComparisonThreshold_level hreferenceCenter he
      rw [hexpr] at h
      dsimp only [RateExpression.eval] at h
      have hlevel : 2 - Real.log (δ / 2) ≤ level :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith only [h, hlevel]
    have hre := (abs_le.mp ((A.test i).geometry.angular_real sign j l z
      ((hjp.trans hpchild).trans hcl.le) hz)).2
    have hupper : x l ≤ Real.exp (P.referenceLog l z.re + 1) := by
      calc
        _ ≤ ‖D.scale l z‖ := Complex.re_le_norm _
        _ = Real.exp (D.logarithm l z).re := by rw [BandDetermination.scale, Complex.norm_exp]
        _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [P, D]; linarith only [hre, hgeometry.1])
    have hexp : Real.exp (P.referenceLog l z.re + 1) ≤
        δ * (Real.exp (P.referenceLog child z.re - 1) / 2) := by
      calc
        _ ≤ Real.exp (Real.log (δ / 2) + (P.referenceLog child z.re - 1)) :=
          Real.exp_le_exp.mpr (by linarith only [hgap])
        _ = _ := by rw [Real.exp_add, Real.exp_log (half_pos hδ)]; ring
    exact (hupper.trans hexp).trans (mul_le_mul_of_nonneg_left hleading hδ.le)
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child hδ.le hbefore hx htail
    (htolerance r child hpositive)
  have hbackground := controlled_background_norm_le A (r := r) hz hgeometry.2
  have hbg : -H ≤ (D.background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hloglower : a / 4 * Real.exp (P.referenceLog child z.re - 1) - H ≤
      (D.logarithm r z).re := by
    have hcoeffleading := mul_le_mul_of_nonneg_right (hcoeff r child hpositive)
      (Real.exp_pos (P.referenceLog child z.re - 1)).le
    have hpay := mul_le_mul_of_nonneg_left hleading (half_pos hpositive).le
    have heq := dependent_real_equation (A.test i).geometry hz hr
    change (D.logarithm r z).re = (∑ l, F.coefficient r l * x l) + (D.background z r).re at heq
    linarith only [hsum, hpay, hcoeffleading, hbg, heq]
  have href := dependent_referenceLog_le_exp_leading A (j := j) (sign := sign) hu hr hbefore horder
  have hrow : (∑ l, |F.coefficient r l|) ≤ S :=
    Finset.single_le_sum (f := fun r : Fin m => ∑ l : Fin m, |F.coefficient r l|)
      (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
  have hrefupper : P.referenceLog r z.re ≤ S * Real.exp (P.referenceLog child z.re) + A.commonBound :=
    href.trans (add_le_add (mul_le_mul_of_nonneg_right hrow (Real.exp_pos _).le) le_rfl)
  have hcS : 2 * c * S ≤ a * Real.exp (-1) / 4 := by
    have heq : c * (8 * (1 + S)) = a * Real.exp (-1) := div_mul_cancel₀ _ (by positivity)
    nlinarith only [heq, hc.le]
  have hrefpay := mul_le_mul_of_nonneg_left hrefupper (show 0 ≤ 2 * c by positivity)
  have hscalePay := mul_le_mul_of_nonneg_right hcS (Real.exp_pos (P.referenceLog child z.re)).le
  have hexp : Real.exp (P.referenceLog child z.re - 1) =
      Real.exp (-1) * Real.exp (P.referenceLog child z.re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfloor : H + 2 * c * A.commonBound ≤ c * P.referenceLog r z.re := by
    have hlevel : (H + 2 * c * A.commonBound) / c ≤ level :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h := (div_le_iff₀ hc).mp (hlevel.trans (hlogfloor r))
    linarith only [h]
  rw [hexp] at hloglower
  nlinarith only [hloglower, hrefpay, hscalePay, hfloor]

/-- Every actual later-child cutoff cost retains a fixed exponential of
its reference logarithm, including its optional secondary cosine. -/
theorem exists_later_cutoffSource_exponential_reference_bound_displayed
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    {W : ℝ} (hW : 0 < W) :
    ∃ c : ℝ, 0 < c ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = bandRetainedSlope W 1 ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (c * (A.test i).path.referenceLog r z.re) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨logFar, _, _, hlog⟩ := exists_supported_cutoff_log_threshold G Q
  obtain ⟨cosineFar, K, hK, hcombinedReady, hcosine⟩ :=
    exists_secondary_cosine_threshold (combineCoupledFarThreshold base logFar) Q
  obtain ⟨c, hc, fractionFar, M, hMEq, hM, hM64, hcosineReady, hfraction⟩ :=
    exists_later_child_log_reference_threshold_displayed cosineFar hW
  let H : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
  obtain ⟨T, hT, hscalar⟩ := exists_exp_div_pow_ge_affine (a / 2)
    (2 * (A.commonBound + 1)) (Q.bufferPower : ℝ)
    (H / 2 + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision)
    (Q.bufferPower + 5) (half_pos ha) (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold fractionFar T
  refine ⟨c / 2, half_pos hc, far, M, hMEq, hM, hM64, fun i u h =>
    (combineCoupledFarThreshold_ready
      (hcombinedReady i u (hcosineReady i u (raiseComparisonThreshold_ready_base h)))).1, ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hready hslope hheight hactive
  have hreadyFraction := raiseComparisonThreshold_ready_base hready
  have hreadyCosine := hcosineReady i z.re hreadyFraction
  have hreadyLog := (combineCoupledFarThreshold_ready
    (hcombinedReady i z.re hreadyCosine)).2
  have hband := (G.packet i sign).source_in_band q hactive
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign
    ((G.packet i sign).sourceBand q)).logarithm r z).re
  let loss := -1 - (Q.bufferPower : ℝ) * (f + Real.log K)
  have hfT : T ≤ f := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
    have h := raiseComparisonThreshold_level hready he
    rwa [hexpr] at h
  have hf1 : 1 ≤ f := hT.trans hfT
  have hloss : loss ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hf1, hlogK])
    dsimp only [loss]
    linarith only [hproduct]
  have hleading := hlog i sign q r child z hz hreadyLog hactive hr hrj hjchild
    hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith only [hf1]) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) - H ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hpay : (Q.bufferPower : ℝ) * f +
      (H / 2 + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision) ≤
      (a * Real.exp f / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5))) / 2 := by
    convert hscalar f hfT using 1
    ring
  have hfraction' := hfraction i sign hp ((G.packet i sign).sourceBand q) r child z
    ((G.packet i sign).sourceBand_le q) hpchild hr hpositive hchildbefore hband
    hreadyFraction hslope hheight
  have hlogcost : c / 2 * (A.test i).path.referenceLog r z.re ≤
      Real.log G.sourcePrecision + g + loss := by
    change c * (A.test i).path.referenceLog r z.re ≤ g at hfraction'
    dsimp only [loss]
    nlinarith only [hfraction', hloglower, hpay]
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hactive
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (c / 2 * (A.test i).path.referenceLog r z.re) ≤
      G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change _ ≤ G.sourcePrecision * Real.exp g
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g) :=
          Real.exp_le_exp.mpr (by linarith only [hlogcost, hloss])
        _ = _ := by rw [Real.exp_add, Real.exp_log G.sourcePrecision_positive]
    | some l =>
      have hcos := hcosine i sign ((G.packet i sign).sourceBand q) r child l z hband
        hreadyCosine hr hrj (hlater l rfl) hchildbefore
      change Real.exp loss ≤ Real.cos _ at hcos
      change _ ≤ G.sourcePrecision * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log G.sourcePrecision + g + loss) := Real.exp_le_exp.mpr hlogcost
        _ = G.sourcePrecision * (Real.exp g * Real.exp loss) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log G.sourcePrecision_positive]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) G.sourcePrecision_positive.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hpositive := (Real.exp_pos (c / 2 * (A.test i).path.referenceLog r z.re)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left G.sourcePrecision_positive).mp hpositive).le
  exact hbaseline.trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg).trans hcost)

/-- Later-child cutoffs in the large-reference regime pay the preceding
proxy scale divided by its rate, with coefficient one. -/
theorem exists_large_reference_cutoffSource_preceding_proxy_bound_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) <
            (A.test i).path.referenceLog r z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨c, hc, costFar, Mc, hMcEq, hMc, _, hbase, hcost⟩ :=
    exists_later_cutoffSource_exponential_reference_bound_displayed Q base hW
  obtain ⟨T₀, hT₀, habsorb⟩ := exists_three_halves_linear_absorption hc ε
  let reference := enlargeCoupledFarThreshold costFar T₀
  obtain ⟨far, Mg, hMgEq, hMg, hMg64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q reference hW hε hεW
  let M := max Mc Mg
  refine ⟨far, M, by simp only [M, hMcEq, hMgEq], hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hlarge hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hlog : T₀ ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rwa [hexpr] at h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact hT₀.trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hreferenceBound := habsorb _ _ hlog hlarge.le
  have hexp : Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (c * (A.test i).path.referenceLog r z.re) := by
    apply Real.exp_le_exp.mpr
    linarith only [hre, hreferenceBound]
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference)
    ((le_max_left _ _).trans hslope) hheight hactive
  exact (div_le_self (Real.exp_pos _).le hrateOne).trans (hexp.trans hsource)

/-- Actual dependent preceding tubes give the required exponential
coordinate-over-rate lower bound for every active join source. -/
theorem exists_joinSource_preceding_proxy_bound_displayed (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ d : ℝ, d = G.sourcePrecision * Real.exp (-ε) ∧ 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (j : Fin m) (hj : j < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join j hj →
        ∀ z : ℂ, PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re) ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨reference, hbase, hreference⟩ := exists_joinSource_preceding_reference_bound Q base
  obtain ⟨far, M, hMEq, hM, hM64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q reference hW hε hεW
  let d := G.sourcePrecision * Real.exp (-ε)
  refine ⟨d, rfl, mul_pos G.sourcePrecision_positive (Real.exp_pos _), far, M, hMEq, hM, hM64,
    fun i u h => hbase i u (hreferenceReady i u h), ?_⟩
  intro i sign hp q j hj hmechanism z hdep hstart hready hmargin hslope hheight hactive
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hre])
  have hcost := hreference i sign hp q j hj hmechanism z
    (hreferenceReady i z.re hready) hactive
  calc
    _ = G.sourcePrecision *
        (Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re /
          (A.test i).path.rate (previousLevel p hp) z.re) := by dsimp only [d]; ring
    _ ≤ G.sourcePrecision * (Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
          (A.test i).path.rate (previousLevel p hp) z.re) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp hrate.le) G.sourcePrecision_positive.le
    _ = G.sourcePrecision * (A.test i).path.joinCost (previousLevel p hp) z.re := rfl
    _ ≤ _ := hcost

/-- Early-child cutoffs pay the actual preceding exponential coordinate
divided by its rate, with coefficient one and common thresholds. -/
theorem exists_early_cutoffSource_preceding_proxy_bound_displayed (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → child < p → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨costFar, hbase, hcost⟩ := exists_active_cutoffSource_cost_threshold Q base
  let level := max 1 ε
  let reference := enlargeCoupledFarThreshold costFar level
  obtain ⟨far, M, hMEq, hM, hM64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q reference hW hε hεW
  refine ⟨far, M, hMEq, hM, hM64,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hchildp z hz hdep hstart hready hmargin hslope hheight hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  have horder := referenceLog_antitone_of_enlarged_ready costFar
    (zero_le_one.trans (le_max_left _ _)) hreadyReference
  have hchildprev : child ≤ previousLevel p hp := by
    change child.val ≤ p.val - 1
    change child.val < p.val at hchildp
    omega
  have hlogOrder := horder hchildprev
  have hlog : ε ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (2 * (A.test i).path.referenceLog child z.re) := by
    apply Real.exp_le_exp.mpr
    linarith only [hre, hlog, hlogOrder]
  have hsource := hcost i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference) hactive
  exact (div_le_self (Real.exp_pos _).le hrateOne).trans (hexp.trans hsource)

/-- Every actual later-child cutoff in the small-reference regime pays
the preceding real scale divided by its rate with one common coefficient. -/
theorem exists_small_reference_cutoffSource_reference_bound_displayed
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ} (hW : 0 < W)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) :
    ∃ d : ℝ, d = smallReferenceCost G.sourcePrecision elow ∧ 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = bandRetainedSlope W 1 ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          (A.test i).path.referenceLog r z.re ≤
            Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨c, hcEq, hc, cosineFar, hbase, hcosine⟩ :=
    exists_inner_source_cosine_threshold_of_collar_displayed Q base elow helow hepslow
  obtain ⟨realFar, hcosineReady, hreal⟩ := exists_small_reference_real_error_threshold Q cosineFar
    hW (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨phaseFar, M, hMEq, hM, hM64, hrealReady, hphase⟩ :=
    exists_band_retained_tube_phase_threshold_displayed realFar hW zero_lt_one
  obtain ⟨ratioFar, hphaseReady, hratio⟩ := exists_rate_ratio_half_gap_threshold Q phaseFar
  let far := enlargeCoupledFarThreshold ratioFar 1
  let e := min c 1 / 2
  have he : 0 < e := half_pos (lt_min hc zero_lt_one)
  have hec : e ≤ c := (half_le_self (lt_min hc zero_lt_one).le).trans (min_le_left _ _)
  have hehalf : e ≤ 1 / 2 := by dsimp only [e]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let d := G.sourcePrecision * e * Real.exp (-(1 / 4 : ℝ))
  have hd : 0 < d := mul_pos (mul_pos G.sourcePrecision_positive he) (Real.exp_pos _)
  refine ⟨d, by simp only [d, e, hcEq, smallReferenceCost], hd, far, M, hMEq, hM, hM64, fun i u h => hbase i u
    (hcosineReady i u (hrealReady i u (hphaseReady i u (raiseComparisonThreshold_ready_base h)))), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hready hmargin hslope hheight hsmall hactive
  let P := (A.test i).path
  let j := (G.packet i sign).sourceBand q
  let s := previousLevel p hp
  let T := P.referenceLog s z.re
  let g := P.referenceLog r z.re - T
  let L := P.rate s z.re
  let f := (((A.test i).geometry.determination sign j).logarithm r z).re
  have hband := (G.packet i sign).source_in_band q hactive
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hrate (l : Fin m) : 0 < P.rate l z.re := (A.test i).geometry.rates_positive true l z.re
    (by rwa [(A.test i).geometry.common_start])
  have hrprevious : r ≤ s := by
    have hjp := (G.packet i sign).sourceBand_le q
    change r.val < ((G.packet i sign).sourceBand q).val at hrj
    change ((G.packet i sign).sourceBand q).val ≤ p.val at hjp
    change r.val ≤ p.val - 1
    omega
  have hratioReady := raiseComparisonThreshold_ready_base hready
  have hphaseCenter := hphaseReady i z.re hratioReady
  have hrealCenter := hrealReady i z.re hphaseCenter
  have hcosineCenter := hcosineReady i z.re hrealCenter
  have horder := referenceLog_antitone_of_enlarged_ready ratioFar zero_le_one hready
  have hg : 0 ≤ g := sub_nonneg.mpr (horder hrprevious)
  have hL1 : 1 ≤ L := by
    obtain ⟨a, ha, hexpr⟩ := A.speed_comparisons s
    have h := raiseComparisonThreshold_level hready ha
    rwa [hexpr] at h
  have hrealError := hreal i sign hp j r child z ((G.packet i sign).sourceBand_le q)
    hpchild hrprevious hr hpositive hchildbefore hband hrealCenter hmargin
    (hM64.trans hslope) hheight hsmall
  have hlogLower : T + 3 * g / 4 - 1 / 4 ≤ f := by
    have h := (abs_le.mp hrealError).1
    dsimp only [g, T, f, j, s, P] at *
    linarith only [h]
  have hexp : Real.exp (T - 1 / 4) ≤ Real.exp f :=
    Real.exp_le_exp.mpr (by linarith only [hlogLower, hg])
  have heOne : e ≤ 1 := hehalf.trans (by norm_num)
  have hsimple : e * Real.exp (T - 1 / 4) / L ≤ Real.exp f := by
    calc
      _ ≤ e * Real.exp (T - 1 / 4) := div_le_self (mul_nonneg he.le (Real.exp_pos _).le) hL1
      _ ≤ Real.exp (T - 1 / 4) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right heOne (Real.exp_pos (T - 1 / 4)).le
      _ ≤ _ := hexp
  have hbaseline : e * Real.exp (T - 1 / 4) / L ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none => exact hsimple
    | some l =>
      change _ ≤ Real.exp f * Real.cos _
      by_cases hjp : j < p
      · have hcos := hcosine i sign q l z hjp (hlater l rfl) hz hcosineCenter hactive
        have hrl : r < l := hrj.trans_le (hlater l rfl)
        have hrateOrder := (A.test i).geometry.real_rate_order sign j r l z.re hband.1 hrl
        have hrateRatio := hratio i r s z.re hu hratioReady hrprevious
        have hden : P.rate l z.re ≤ L * Real.exp (g / 2) := hrateOrder.le.trans hrateRatio
        have hcosPay : c / (L * Real.exp (g / 2)) ≤ Real.cos
            ((((A.test i).geometry.determination sign j).logarithm l z).im) :=
          (div_le_div_of_nonneg_left hc.le (hrate l) hden).trans hcos
        have hexpHalf : Real.exp (T - 1 / 4 + g / 2) ≤ Real.exp f :=
          Real.exp_le_exp.mpr (by linarith only [hlogLower, hg])
        calc
          _ ≤ c * Real.exp (T - 1 / 4) / L :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hec (Real.exp_pos _).le) (hrate s).le
          _ = Real.exp (T - 1 / 4 + g / 2) * (c / (L * Real.exp (g / 2))) := by
            rw [Real.exp_add]
            field_simp [(hrate s).ne', Real.exp_ne_zero (g / 2)]
          _ ≤ Real.exp f * (c / (L * Real.exp (g / 2))) :=
            mul_le_mul_of_nonneg_right hexpHalf (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hcosPay (Real.exp_pos _).le
      · have hj : j = p := le_antisymm ((G.packet i sign).sourceBand_le q) (le_of_not_gt hjp)
        have hpl : p ≤ l := by
          calc
            p = j := hj.symm
            _ ≤ l := hlater l rfl
        have hphaseUnit := hphase i sign hp j l z ((G.packet i sign).sourceBand_le q) hpl
          hband hphaseCenter hslope hheight
        have hcos : (1 : ℝ) / 2 ≤ Real.cos
            ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
          have h := abs_le.mp hphaseUnit
          nlinarith [Real.one_sub_sq_div_two_le_cos
            (x := (((A.test i).geometry.determination sign j).logarithm l z).im)]
        calc
          _ ≤ e * Real.exp (T - 1 / 4) := div_le_self (by positivity) hL1
          _ ≤ (1 / 2 : ℝ) * Real.exp f := mul_le_mul hehalf hexp (Real.exp_pos _).le (by norm_num)
          _ ≤ _ := by simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hcos (Real.exp_pos f).le
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hactive
  rw [hmechanism] at hcost
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
    (div_pos (mul_pos he (Real.exp_pos _)) (hrate s)).le.trans hbaseline
  calc
    _ = G.sourcePrecision * (e * Real.exp (T - 1 / 4) / L) := by
      dsimp only [d, T, L, s, P]
      rw [show (A.test i).path.referenceLog (previousLevel p hp) z.re - 1 / 4 =
        (A.test i).path.referenceLog (previousLevel p hp) z.re + -(1 / 4 : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ G.sourcePrecision *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
      mul_le_mul_of_nonneg_left hbaseline G.sourcePrecision_positive.le
    _ ≤ ((G.packet i sign).source q).costLower *
        (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z :=
      mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg
    _ ≤ _ := hcost

/-- The actual dependent preceding proxy changes only the common positive
coefficient in the small-reference cutoff rectangle bound. -/
theorem exists_small_reference_cutoffSource_preceding_proxy_bound_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) :
    ∃ d : ℝ, d = smallReferenceCost G.sourcePrecision elow * Real.exp (-ε) ∧ 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          (A.test i).path.referenceLog r z.re ≤
            Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨d₀, hd₀Eq, hd₀, costFar, Mc, hMcEq, hMc, hMc64, hbase, hcost⟩ :=
    exists_small_reference_cutoffSource_reference_bound_displayed Q base hW elow helow hepslow
  obtain ⟨far, Mg, hMgEq, hMg, hMg64, hcostReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q costFar hW hε hεW
  let d := d₀ * Real.exp (-ε)
  let M := max Mc Mg
  refine ⟨d, by simp only [d, hd₀Eq], mul_pos hd₀ (Real.exp_pos _), far, M, by simp only [M, hMcEq, hMgEq],
    hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (hcostReady i u h), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hsmall hactive
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (hcostReady i z.re hready) hmargin ((le_max_left _ _).trans hslope) hheight hsmall hactive
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hre])
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  calc
    _ = d₀ * (Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re) /
        (A.test i).path.rate (previousLevel p hp) z.re := by dsimp only [d]; ring
    _ ≤ d₀ * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
        (A.test i).path.rate (previousLevel p hp) z.re :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hd₀.le) hrate.le
    _ ≤ _ := hsource

/-- Every active actual source on the dependent preceding tube has the
same positive coordinate-over-rate cost bound. No source mechanism or
leading child is supplied as an input. -/
theorem exists_source_preceding_proxy_cost_bound_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) :
    ∃ d : ℝ, d = rectangleSourceCost G.sourcePrecision elow ε ∧ 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = sourceCostSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
          (A.test i).path.rate (previousLevel p hp) z.re) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨dj, hdjEq, hdj, joinFar, Mj, hMjEq, hMj, hMj64, hbase, hjoin⟩ :=
    exists_joinSource_preceding_proxy_bound_displayed Q B base hW hε hεW
  obtain ⟨earlyFar, Me, hMeEq, _, _, hjoinReady, hearly⟩ :=
    exists_early_cutoffSource_preceding_proxy_bound_displayed Q B joinFar hW hε hεW
  obtain ⟨largeFar, Ml, hMlEq, _, _, hearlyReady, hlarge⟩ :=
    exists_large_reference_cutoffSource_preceding_proxy_bound_displayed Q B earlyFar hW hε hεW
  obtain ⟨ds, hdsEq, hds, far, Ms, hMsEq, _, _, hlargeReady, hsmall⟩ :=
    exists_small_reference_cutoffSource_preceding_proxy_bound_displayed Q B largeFar hW hε hεW elow helow hepslow
  let d := min dj (min 1 ds)
  let M := max Mj (max Me (max Ml Ms))
  have hd : 0 < d := lt_min hdj (lt_min zero_lt_one hds)
  have hdj' : d ≤ dj := min_le_left _ _
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hds' : d ≤ ds := (min_le_right _ _).trans (min_le_right _ _)
  have hMjM : Mj ≤ M := le_max_left _ _
  have hMeM : Me ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMlM : Ml ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMsM : Ms ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨d, by simp only [d, hdjEq, hdsEq, rectangleSourceCost], hd, far, M,
    by simp only [M, hMjEq, hMeEq, hMlEq, hMsEq, sourceCostSlope], hMj.trans_le hMjM, hMj64.trans hMjM,
    fun i u h => hbase i u (hjoinReady i u (hearlyReady i u (hlargeReady i u h))), ?_⟩
  intro i sign hp q z hz hdep hstart hready hmargin hslope hheight hactive
  have hreadyLarge := hlargeReady i z.re hready
  have hreadyEarly := hearlyReady i z.re hreadyLarge
  have hreadyJoin := hjoinReady i z.re hreadyEarly
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have hnonneg : 0 ≤ Real.exp (B.logarithm i (previousLevel p hp) z).re /
      (A.test i).path.rate (previousLevel p hp) z.re :=
    div_nonneg (Real.exp_pos _).le hrate.le
  cases hmechanism : ((G.packet i sign).source q).mechanism with
  | join j hj =>
    exact (mul_le_mul_of_nonneg_right hdj' hnonneg).trans
      (hjoin i sign hp q j hj hmechanism z hdep hstart hreadyJoin hmargin
        (hMjM.trans hslope) hheight hactive)
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    by_cases hchildp : child < p
    · have hcost := hearly i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
        child hpositive hchildbefore hchildp z hz hdep hstart hreadyEarly hmargin
        (hMeM.trans hslope) hheight hactive
      exact (mul_le_mul_of_nonneg_right hd1 hnonneg).trans (by simpa using hcost)
    · have hpchild : p ≤ child := le_of_not_gt hchildp
      by_cases hsmallReference : (A.test i).path.referenceLog r z.re ≤
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2)
      · have hcost := hsmall i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
          child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin
          (hMsM.trans hslope) hheight hsmallReference hactive
        exact (mul_le_mul_of_nonneg_right hds' hnonneg).trans (by
          simpa only [mul_div_assoc] using hcost)
      · have hcost := hlarge i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
          child hpositive hchildbefore hpchild z hz hdep hstart hreadyLarge hmargin
          (hMlM.trans hslope) hheight (lt_of_not_ge hsmallReference) hactive
        exact (mul_le_mul_of_nonneg_right hd1 hnonneg).trans (by simpa using hcost)

/-- One positive amplitude suffices before every target, rate and local
cost is chosen. Only the fixed precision, cost comparison and transport
slack enter its choice. -/
theorem exists_stripWeight_amplitude_for_half_cost_displayed {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (slack : ℝ) :
    ∃ a : ℝ, a = c * d / Real.exp (1 + slack) ∧ 0 < a ∧ ∀ (κ η X₀ rate₀ rate cost : ℝ) (z : ℂ),
      0 ≤ κ → 0 ≤ η → κ + η ≤ 1 → 0 < rate₀ → 0 < rate → X₀ - 1 ≤ z.re →
      rate ≤ rate₀ * Real.exp (η * (z.re - X₀) + slack) →
      d * (Real.exp z.re / rate) ≤ cost →
      (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤ c / 2 * cost := by
  let a := c * d / Real.exp (1 + slack)
  have ha : 0 < a := div_pos (mul_pos hc hd) (Real.exp_pos _)
  refine ⟨a, rfl, ha, ?_⟩
  intro κ η X₀ rate₀ rate cost z hκ hη hdecay hrate₀ hrate hx htransport hcost
  apply stripWeight_re_le_half_cost hκ hη hdecay ha.le hrate₀ hrate hx htransport hc.le ?_ hcost
  exact le_of_eq (div_mul_cancel₀ _ (Real.exp_ne_zero _))

/-- One positive amplitude pays half of every actual source cost on the
dependent preceding rectangle, using rate transport from a common earlier
cut. Every gauged source retains its negative half-cost and the original
common prefactor. The cut, anchor, curvature and source are chosen later. -/
theorem exists_preceding_rectangle_paid_sources_displayed
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (elow : ℝ) (helow : 0 < elow) (hepslow : ∀ i j, elow ≤ (A.test i).geometry.epsilon j) :
    ∃ a : ℝ, a = rectangleAmplitude G.sourcePrecision elow ε ∧ 0 < a ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), M = max (sourceCostSlope m W ε) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (t u₀ κ : ℝ) (z : ℂ),
        (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
        let weight := stripWeight κ (X₀ - 1)
          (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)
        X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
        (((G.packet i sign).source q).value z ≠ 0 →
          weight.re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤
          G.commonBound * Real.exp (-(G.sourcePrecision / 2) *
            ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤ G.commonBound := by
  obtain ⟨d, hdEq, hd, costFar, Mc, hMcEq, hMc, hMc64, hbase, hcost⟩ :=
    exists_source_preceding_proxy_cost_bound_displayed Q B base hW hε hεW elow helow hepslow
  obtain ⟨geometryFar, Mg, hMgEq, _, _, hcostReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed B Q costFar hW hε hεW
  obtain ⟨far, hgeometryReady, htransport⟩ :=
    exists_coupled_rectangle_rate_transport_threshold geometryFar (η := (1 : ℝ) / 4) (by norm_num)
  obtain ⟨a, haEq, ha, hpay⟩ := exists_stripWeight_amplitude_for_half_cost_displayed
    G.sourcePrecision_positive hd ((1 : ℝ) / 4 * (2 + 0 + ε))
  let M := max Mc Mg
  refine ⟨a, by rw [haEq, hdEq]; rfl, ha, far, M, by simp only [M, hMcEq, hMgEq], hMc.trans_le (le_max_left _ _), hMc64.trans (le_max_left _ _),
    fun i u h => hbase i u (hcostReady i u (hgeometryReady i u h)), ?_⟩
  intro i sign hp q t u₀ κ z ht hreadyt htu₀ htz hκ hκsmall hz hdep hstart hready
    hmargin hslope hheight
  dsimp only
  intro hx
  have hreadyGeometry := hgeometryReady i z.re hready
  have hcoordinates := hgeometry i hp z hdep hstart hreadyGeometry hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have hrate₀ : 0 < (A.test i).path.rate (previousLevel p hp) u₀ :=
    (A.test i).geometry.rates_positive true (previousLevel p hp) u₀
      ((far.room_ready i t ht hreadyt true (previousLevel p hp)).trans_le htu₀)
  have hcoordinateError : |(A.test i).path.referenceLog (previousLevel p hp) z.re -
      (B.logarithm i (previousLevel p hp) z).re| ≤ ε := by
    rw [abs_sub_comm]
    exact hcoordinates.2.1
  have hrateTransport := htransport i t ht hreadyt (previousLevel p hp) u₀ z.re
    ((A.test i).path.referenceLog (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) z).re 0 ε htu₀ htz hx
    (by simp) hcoordinateError
  let weight : ℂ → ℂ := fun w => stripWeight κ
    ((A.test i).path.referenceLog (previousLevel p hp) u₀ - 1)
    (a * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) u₀) /
      (A.test i).path.rate (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) w)
  have hpayment : ((G.packet i sign).source q).value z ≠ 0 →
      (weight z).re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z := by
    intro hactive
    exact hpay κ ((1 : ℝ) / 4) _ _ _ _ (B.logarithm i (previousLevel p hp) z)
      hκ (by norm_num) (by linarith only [hκsmall]) hrate₀ hrate hx hrateTransport
      (hcost i sign hp q z hz hdep hstart (hcostReady i z.re hreadyGeometry) hmargin
        ((le_max_left _ _).trans hslope) hheight hactive)
  exact ⟨hpayment, norm_exp_weight_mul_proxy_source_le_half_cost B hz hpayment,
    norm_exp_weight_mul_proxy_source_le_commonBound B hz hpayment⟩

#print axioms inner_source_owning_cosine_ge_half_on_collar'
#print axioms exists_inner_source_cosine_threshold_of_collar_displayed
#print axioms exists_band_retained_tube_phase_threshold_displayed
#print axioms exists_later_child_log_reference_threshold_displayed
#print axioms exists_later_cutoffSource_exponential_reference_bound_displayed
#print axioms exists_large_reference_cutoffSource_preceding_proxy_bound_displayed
#print axioms exists_joinSource_preceding_proxy_bound_displayed
#print axioms exists_early_cutoffSource_preceding_proxy_bound_displayed
#print axioms exists_small_reference_cutoffSource_reference_bound_displayed
#print axioms exists_small_reference_cutoffSource_preceding_proxy_bound_displayed
#print axioms exists_source_preceding_proxy_cost_bound_displayed
#print axioms exists_stripWeight_amplitude_for_half_cost_displayed
#print axioms exists_preceding_rectangle_paid_sources_displayed

end Hilbert16.CleanRoom
