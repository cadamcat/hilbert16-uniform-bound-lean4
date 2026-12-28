import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyGrowth
/-! # Growth of the chosen holomorphic proxy

The outer raw growth and safe columns give growth on the analytic
proxy, with a threshold that keeps the original clock allowance.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem exists_coupled_proxy_side_growth_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (raw : CoupledGrowth G) (_hp : 0 < p.val)
    {v : ℝ} (proxyClock : ClockValuesAtMost B.far.threshold v)
    (rawClock : ClockValuesAtMost raw.threshold v) :
    ∃ (farS : CoupledFarThreshold G) (Cs : ℝ), 0 ≤ Cs ∧ ClockValuesAtMost farS.threshold v ∧
      ∀ i z, z ∈ frontier (B.domain i) → B.x i z = 0 →
        farS.threshold.Ready (A.test i).path z.re →
        (A.test i).workingAnchor - R.backstep + raw.backstep ≤ z.re →
        (A.test i).workingAnchor - R.backstep < z.re →
        logPlusNorm (B.value i z) ≤ Cs * (B.scale i p z).re := by
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds one_pos)).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨T0, hT01, hT0⟩ := exists_exp_div_pow_ge_affine 1 1 0 2 Q.bufferPower one_pos one_pos
  set T := T0 + 3 with hTdef
  have hT : 3 ≤ T := by linarith
  have hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower) :=
    fun f hf => hT0 f (by linarith)
  have hUb' : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2 :=
    fun v hv => hUb v hv
  let base := appendRateThreshold B.far raw.threshold raw.threshold_expressions
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base
    (clockValuesAtMost_append_same proxyClock rawClock) (Ub + 1)
  have hK0 : 0 < raw.constant := raw.constant_positive
  refine ⟨enlargeCoupledFarThresholdClockFree floor (T + 1), 2 * raw.constant, by positivity,
    floorClock.enlargeClockFree _, ?_⟩
  intro i z hzf hx hready hmargin hzw
  have hz := frontier_subset_closure hzf
  have hfl := raiseComparisonThreshold_ready_base hready
  have hrawReady := (appendRateThreshold_ready (hfloorBase i z.re hfl)).2
  have hBready := (appendRateThreshold_ready (hfloorBase i z.re hfl)).1
  have hstart := commonStart_le_of_mem_closure_proxy B hz
  have hU := hfloor i z.re ((A.test i).geometry.path_start.trans hstart) hfl
  have hfp : T + 1 ≤ (A.test i).path.referenceLog p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have hl := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at hl
    exact hl
  obtain ⟨sign, hzo, hzfr⟩ := B.side_fringe i z hzf hx
  have hside := raw.side_growth i sign z hmargin hzo hzfr hrawReady
  set W : Set ℂ := coupledDomain (A.test i).geometry sign p ∩
    {w : ℂ | Ub < w.re ∧ (A.test i).workingAnchor - R.backstep < w.re} with hW
  have hWopen : IsOpen W := (Q.domains_open i sign).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_re))
  have hzW : z ∈ W := ⟨hzo, show Ub < z.re by linarith, hzw⟩
  have hcl : z ∈ closure (B.domain i ∩ W) := by
    have := hWopen.inter_closure ⟨hzW, hz⟩
    rwa [inter_comm] at this
  have hsub : B.domain i ∩ W ⊆ closure (B.domain i) := inter_subset_left.trans subset_closure
  have hfull : z ∈ fullCoupledDomain (A.test i).geometry p := ⟨sign, hzo⟩
  have hfullOpen := fullCoupledDomain_isOpen Q i
  have hvalAt : ContinuousAt (fullCoupledValue G i) z :=
    (contDiffOn_fullCoupledValue Q i z hfull
      ⟨hzw.le, raw.source_ready i z.re hrawReady⟩).continuousAt
  have hrateAt : ContinuousAt (fullCoupledRate G i p) z :=
    ((contDiffOn_fullCoupledRate Q i p le_rfl).continuousOn z hfull).continuousAt
      (hfullOpen.mem_nhds hfull)
  have hvalue : ∀ w ∈ B.domain i, B.value i w = fullCoupledValue G i w := by
    rintro w ⟨s', hw'⟩
    rw [B.value_on i s' hw', fullCoupledValue_eqOn Q i s' ((B.narrowing i).coupled_subset s' hw')]
  have hrate : ∀ w ∈ B.domain i, B.rawRate i p w = fullCoupledRate G i p w := by
    rintro w ⟨s', hw'⟩
    rw [B.rate_on i s' p le_rfl hw',
      fullCoupledRate_eqOn Q i s' p le_rfl ((B.narrowing i).coupled_subset s' hw')]
  have : (𝓝[B.domain i ∩ W] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hvz : B.value i z = (G.packet i sign).value z := by
    have hsubW : B.domain i ∩ W ⊆ closure (fullCoupledDomain (B.narrowing i).geometry p) ∩
        {w | (A.test i).workingAnchor - R.backstep ≤ w.re ∧
          B.far.threshold.Ready (A.test i).path w.re} :=
      fun w hw => ⟨subset_closure hw.1, le_of_lt hw.2.2.2, B.ready i w hw.1⟩
    have h1 := ((B.value_continuous i) z ⟨hz, hzw.le, hBready⟩).mono hsubW
    have h3 : Tendsto (B.value i) (𝓝[B.domain i ∩ W] z) (𝓝 (fullCoupledValue G i z)) :=
      hvalAt.continuousWithinAt.tendsto.congr'
        (eventually_nhdsWithin_of_forall fun w hw => (hvalue w hw.1).symm)
    rw [tendsto_nhds_unique h1.tendsto h3]
    exact fullCoupledValue_eqOn Q i sign hzo
  have hscaleCont : ContinuousWithinAt
      (fun w => ‖B.scale i p w - fullCoupledRate G i p w‖) (B.domain i ∩ W) z :=
    ((((B.scale_holomorphic i p le_rfl).continuousOn z hz).mono hsub).sub
      hrateAt.continuousWithinAt).norm
  have hnear : ‖B.scale i p z - fullCoupledRate G i p z‖ ≤ 1 := by
    refine ContinuousWithinAt.closure_le (f := fun w => ‖B.scale i p w - fullCoupledRate G i p w‖)
      (g := fun _ => (1 : ℝ)) hcl hscaleCont continuousWithinAt_const ?_
    rintro w ⟨hw, -, hwU, -⟩
    have happrox := B.scale_approximation i p w le_rfl hw
    rw [hrate w hw] at happrox
    exact happrox.trans (hUb' w.re (le_of_lt hwU)).1.le
  rw [fullCoupledRate_eqOn Q i sign p le_rfl hzo] at hnear
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnear)).1
  simp only [Complex.sub_re] at hre
  have h1 := (proxy_scale_and_log_re_ge_one_of_mem_closure Q B hUb' hT hTbuf hz
    (by linarith) (by linarith)).1
  rw [hvz]
  nlinarith


theorem coupledProxyGrowth_of_raw_clockWithin (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (raw : CoupledGrowth G) (hpos : 0 < p.val)
    (farS : CoupledFarThreshold G) {v : ℝ}
    (proxyClock : ClockValuesAtMost B.far.threshold v) (sideClock : ClockValuesAtMost farS.threshold v)
    (rawClock : ClockValuesAtMost raw.threshold v) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hside : ∀ i z, z ∈ frontier (B.domain i) → B.x i z = 0 →
      farS.threshold.Ready (A.test i).path z.re →
      (A.test i).workingAnchor - R.backstep + raw.backstep ≤ z.re →
      (A.test i).workingAnchor - R.backstep < z.re →
      logPlusNorm (B.value i z) ≤ Cs * (B.scale i p z).re) :
    ∃ g : CoupledProxyGrowth G B, g.backstep = max raw.backstep 1 ∧ ClockValuesAtMost g.far.threshold v := by
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds one_pos)).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨T0, hT01, hT0⟩ := exists_exp_div_pow_ge_affine 1 1 0 2 Q.bufferPower one_pos one_pos
  set T := T0 + 3 with hTdef
  have hT : 3 ≤ T := by linarith
  have hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower) :=
    fun f hf => hT0 f (by linarith)
  let base0 := combineCoupledFarThreshold B.far farS
  let base1 := appendRateThreshold base0 raw.threshold raw.threshold_expressions
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base1
    (clockValuesAtMost_append_same (clockValuesAtMost_combine proxyClock sideClock) rawClock) (Ub + 1)
  let far := enlargeCoupledFarThresholdClockFree floor (T + 1)
  have hreadyFacts : ∀ i u, far.threshold.Ready (A.test i).path u →
      (B.far.threshold.Ready (A.test i).path u ∧ farS.threshold.Ready (A.test i).path u ∧
        raw.threshold.Ready (A.test i).path u) ∧
      ((A.test i).path.start ≤ u → Ub + 1 < u) ∧
      T + 1 ≤ (A.test i).path.referenceLog p u := by
    intro i u h
    have hfl := raiseComparisonThreshold_ready_base h
    have h1 := appendRateThreshold_ready (hfloorBase i u hfl)
    have h0 := combineCoupledFarThreshold_ready h1.1
    refine ⟨⟨h0.1, h0.2, h1.2⟩, fun hs => hfloor i u hs hfl, ?_⟩
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have hl := enlargeClockFree_level h he (by rw [hexpr]; trivial)
    rw [hexpr] at hl
    exact hl
  set Craw := raw.constant with hCraw
  have hCraw0 : 0 < Craw := raw.constant_positive
  set C := 2 * Craw + Cs + 1 with hC
  have hCpos : 0 < C := by positivity
  have hUb' : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2 :=
    fun v hv => hUb v hv
  have hone : ∀ i z, z ∈ closure (B.domain i) → far.threshold.Ready (A.test i).path z.re →
      1 ≤ (B.scale i p z).re := by
    intro i z hz hready
    obtain ⟨_, hfl, hfp⟩ := hreadyFacts i z.re hready
    have hstart := commonStart_le_of_mem_closure_proxy B hz
    have hU := hfl ((A.test i).geometry.path_start.trans hstart)
    exact (proxy_scale_and_log_re_ge_one_of_mem_closure Q B hUb' hT hTbuf hz (by linarith)
      (by linarith)).1
  refine ⟨{
    far := far
    proxy_ready := fun i u h => (hreadyFacts i u h).1.1
    backstep := max raw.backstep 1
    backstep_nonnegative := le_max_of_le_left raw.backstep_nonnegative
    backstep_root := fun h => absurd h (by omega)
    backstep_pos := fun _ => le_max_right _ _
    constant := C
    constant_positive := hCpos
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }, rfl, floorClock.enlargeClockFree _⟩
  · intro i z hz hready hb
    obtain ⟨sign, hzs⟩ := id hz
    have hzo := (B.narrowing i).coupled_subset sign hzs
    obtain ⟨⟨_, _, hraw⟩, hfl, _⟩ := hreadyFacts i z.re hready
    have hb' : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ z.re := by
      linarith [le_max_left raw.backstep 1]
    have hgrowth := raw.growth i sign z hb' hzo hraw
    rw [← B.value_on i sign hzs] at hgrowth
    have hstart := commonStart_le_of_mem_closure_proxy B (subset_closure hz)
    have hU := hfl ((A.test i).geometry.path_start.trans hstart)
    have happrox := B.scale_approximation i p z le_rfl hz
    rw [B.rate_on i sign p le_rfl hzs] at happrox
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans happrox)).1
    simp only [Complex.sub_re] at hre
    have herr := (hUb' z.re (by linarith)).1
    have h1 := hone i z (subset_closure hz) hready
    have hD := enteringExceptional_nonneg' (A.test i).path p
    have hrate : ((G.packet i sign).rate p z).re ≤ (B.scale i p z).re + 1 := by linarith
    calc logPlusNorm (B.value i z) ≤ Craw * ((G.packet i sign).rate p z).re +
          Craw * (A.test i).path.enteringExceptional p := hgrowth
      _ ≤ C * (B.scale i p z).re + C * (A.test i).path.enteringExceptional p := by
          nlinarith
  · intro i z hzf hx hready hb
    have hbound := hside i z hzf hx (hreadyFacts i z.re hready).1.2.1
      (by linarith [le_max_left raw.backstep 1])
      (by linarith [le_max_right raw.backstep 1])
    have h1 := hone i z (frontier_subset_closure hzf) hready
    nlinarith
  · intro i a ha hreadyI
    have hab : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ a := by
      linarith [le_max_left raw.backstep 1]
    have hwa : (A.test i).workingAnchor - R.backstep + 1 ≤ a := by
      linarith [le_max_right raw.backstep 1]
    have chosen : ∃ u ∈ Set.Icc a (a + R.safeIntervalLength),
        (A.test i).geometry.commonStart < u ∧
        ∀ sign z, z ∈ coupledDomain (A.test i).geometry sign p → z.re = u →
          raw.threshold.Ready (A.test i).path z.re →
          logPlusNorm ((G.packet i sign).value z) ≤ raw.constant * ((G.packet i sign).rate p z).re := by
      by_cases hp : p.val = 0
      · -- The first band has no entering cost, so ordinary growth suffices at the right endpoint.
        have hl := R.safeIntervalLength_positive
        refine ⟨a + R.safeIntervalLength, ⟨by linarith, le_rfl⟩,
          by linarith [raw.backstep_nonnegative], ?_⟩
        intro sign z hz hre hr
        have hg := raw.growth i sign z (by linarith) hz hr
        simpa [FreePath.enteringExceptional, hp] using hg
      · have hca : (A.test i).geometry.commonStart < a := by
          linarith [(A.test i).geometry_backstep]
        obtain ⟨u, hu, hcol⟩ := raw.safe_columns i a hab
          (fun sign j => by rw [(A.test i).geometry.common_start]; exact hca)
          (fun v hv => (hreadyFacts i v (hreadyI v hv)).1.2.2)
        exact ⟨u, hu, hca.trans_le hu.1, hcol⟩
    obtain ⟨u, hu, hcu, hcol⟩ := chosen
    refine ⟨u, hu, ?_⟩
    have hreadyu := hreadyI u hu
    obtain ⟨⟨_, hS, hrawu⟩, hfl, hfp⟩ := hreadyFacts i u hreadyu
    have hU := hfl ((A.test i).geometry.path_start.trans hcu.le)
    have hbound := proxy_column_bound Q B hUb' hT hTbuf hCraw0.le hCs hcu (by linarith)
      (by linarith) (by linarith [hu.1]) (hreadyFacts i u hreadyu).1.1
      (fun sign z hz hre => hcol sign z hz hre (by rw [hre]; exact hrawu))
      (fun z hzf hx hre => hside i z hzf hx (by rw [hre]; exact hS)
        (by rw [hre]; linarith [hu.1]) (by rw [hre]; linarith [hu.1]))
    intro z hz hre
    have h1 := hone i z hz (by rw [hre]; exact hreadyu)
    have := hbound z hz hre
    nlinarith


/-- At positive depth, the raw-to-proxy growth preserves the given width
and clock cap. -/
theorem exists_coupled_proxy_growth_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (raw : CoupledGrowth G) (hp : 0 < p.val) {v : ℝ}
    (proxyClock : ClockValuesAtMost B.far.threshold v) (rawClock : ClockValuesAtMost raw.threshold v) :
    ∃ g : CoupledProxyGrowth G B, g.backstep = max raw.backstep 1 ∧ ClockValuesAtMost g.far.threshold v := by
  obtain ⟨far, Cs, hCs, sideClock, side⟩ := exists_coupled_proxy_side_growth_clockWithin G Q B raw hp
    proxyClock rawClock
  exact coupledProxyGrowth_of_raw_clockWithin Q B raw hp far proxyClock sideClock rawClock hCs side

#print axioms exists_coupled_proxy_side_growth_clockWithin
#print axioms coupledProxyGrowth_of_raw_clockWithin
#print axioms exists_coupled_proxy_growth_clockWithin

end Hilbert16.CleanRoom
