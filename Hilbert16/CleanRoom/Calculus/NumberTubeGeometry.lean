import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundaryFreeIdentity
import Hilbert16.Separation.BoundaryFreeTube
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CappedFreeTube
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DependentTube
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.EntireCapDefs
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.FreeTubeGeometry
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
import Hilbert16.Separation.Pending.EntireCapInputs
import Hilbert16.Separation.Pending.EntireCapReferenceRate
import Hilbert16.Separation.Pending.EntireCapTaylor
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.SideWidth
import Hilbert16.Separation.TubeGeometry
import Hilbert16.Separation.UncappedFreeTube
import Hilbert16.Separation.UncappedTubeGeometry
/-! # Tube geometry with the slope cutoffs displayed

The dependent, free and admissible preceding tube geometries (`TubeGeometry`, `FreeTubeGeometry`,
`AdmissibleTubeGeometry`), each with its slope cutoff displayed as a function of the tube width `W`, the tolerance `ε`
and the number of nodes: `closedTubeSlope`, `dependentTubeSlope`, `freeTubeSlope`, `admissibleTubeSlope`. No constant
of the family enters the cutoffs; only the far thresholds read the family.
Source: `03-separation.tex:959–1058`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The slope cutoff of the closed preceding tubes at the phase `θ`. -/
noncomputable def closedTubeSlope (W θ : ℝ) : ℝ := max 1 (max (16 * W) (8 * W / θ))

/-- The slope cutoff of the dependent preceding tube approximation. -/
noncomputable def dependentApproxSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max 1 (max (64 * W) (2 * (24 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * W ^ 2) / ε))

/-- The slope cutoff of the dependent preceding tubes. -/
noncomputable def dependentTubeSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max (closedTubeSlope W (Real.pi / 4)) (dependentApproxSlope m W ε)

/-- The slope cutoff of the entire capped tube bound. -/
noncomputable def capTubeBoundSlope (W : ℝ) : ℝ := max 1 (64 * W * (2048 * Real.exp 2 + 1))

/-- The slope cutoff of the entire capped tube approximation. -/
noncomputable def cappedApproxSlope (W ε : ℝ) : ℝ :=
  max (capTubeBoundSlope W) (max 1 (2 * (4 * (2048 * Real.exp 2 + 32) * W ^ 2) / ε))

/-- The slope cutoff of the entire capped tubes. -/
noncomputable def cappedTubeSlope (W ε : ℝ) : ℝ := max (closedTubeSlope W (Real.pi / 4)) (cappedApproxSlope W ε)

/-- The slope cutoff of the free preceding tubes. -/
noncomputable def freeTubeSlope (W ε : ℝ) : ℝ :=
  max (closedTubeSlope W (Real.pi / 4)) (max (cappedTubeSlope W ε) (closedTubeSlope W (Real.pi / 4)))

/-- The slope cutoff of the admissible preceding tubes. -/
noncomputable def admissibleTubeSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max (dependentTubeSlope m W ε) (freeTubeSlope W ε)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Points of the proxy domain lie after both common starts. -/
theorem proxy_mem_starts' (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) :
    (B.narrowing i).geometry.commonStart < z.re ∧ (A.test i).geometry.commonStart < z.re := by
  obtain ⟨sign, hsign⟩ := hz
  have hold := (B.narrowing i).coupled_subset sign hsign
  obtain ⟨j, _, hband, _⟩ := hsign
  obtain ⟨a, _, horiginal, _⟩ := hold
  exact ⟨by simpa only [(B.narrowing i).geometry.common_start] using hband.1,
    by simpa only [(A.test i).geometry.common_start] using horiginal.1⟩

/-- One permitted common threshold and slope cutoff include every closed
preceding tube and make its current proxy phase as small as requested.
No preceding-coordinate type or Taylor start margin is required. -/
theorem exists_proxy_closed_tube_central_threshold_displayed (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W θ : ℝ} (hW : 0 < W) (hθ : 0 < θ) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = closedTubeSlope W θ ∧ 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ),
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧ |(B.logarithm i p z).im| ≤ θ := by
  obtain ⟨side, _, hside⟩ := exists_proxy_side_width_threshold B
  obtain ⟨geometry, hcombined, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height (combineCoupledFarThreshold base side) zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds (half_pos hθ)))
  obtain ⟨far, hgeometryReady, hfloor⟩ := exists_coupled_threshold_real_floor geometry U
  let M : ℝ := max 1 (max (16 * W) (8 * W / θ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM16 : 16 * W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 8 * W / θ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, rfl, zero_lt_one.trans_le hM1, hM16,
    fun i u h => (combineCoupledFarThreshold_ready (hcombined i u (hgeometryReady i u h))).1, ?_⟩
  intro i hp z hstart hready hslope hheight
  have hgeometryCenter := hgeometryReady i z.re hready
  have hsideReady := (combineCoupledFarThreshold_ready (hcombined i z.re hgeometryCenter)).2
  have hz := mem_proxy_domain_of_closed_preceding_rate_tube B hp hW hstart
    (fun sign => hside i sign z.re hstart hsideReady) (hM16.trans hslope) hheight
  have hpath := (B.narrowing i).geometry.path_start.trans_lt hstart
  have hcommon : (A.test i).geometry.commonStart < z.re := by
    obtain ⟨sign, hsign⟩ := id hz
    exact (A.test i).geometry.commonStart_lt_of_mem_coupledDomain
      ((B.narrowing i).coupled_subset sign hsign)
  have herror := (hgeometry i z.re hgeometryCenter hcommon).1
  have hproxy : B.error.value z.re ≤ θ / 2 := (hU z.re (hfloor i z.re hpath.le hready).le).le
  have hphase := proxy_current_phase_le_on_preceding_tube B hp hz herror hheight
  have hden : 0 < 1 + precedingSlope (A.test i).path p hp z.re := by
    linarith only [hM1, hslope]
  have hcost : 4 * W / (1 + precedingSlope (A.test i).path p hp z.re) ≤ θ / 2 := by
    apply (div_le_iff₀ hden).mpr
    have hpay := (div_le_iff₀ hθ).mp hMpay
    have hmono := mul_le_mul_of_nonneg_right hslope hθ.le
    nlinarith only [hpay, hmono, hθ]
  exact ⟨hz, by linarith only [hphase, hproxy, hcost]⟩

/-- Any fixed coordinate tolerance is attained throughout all actual
dependent preceding tubes by one common slope cutoff and permitted
threshold. The original left real margin is retained. -/
theorem exists_dependent_preceding_tube_approximation_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = dependentApproxSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ), previousLevel p hp ∉ Set.range F.freeNode →
        z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε := by
  obtain ⟨tube, hbase, htube⟩ := exists_dependent_preceding_tube_bound B Q base hW
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((dependentTubeError B W).tends_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨far, htubeReady, hfloor⟩ := exists_coupled_threshold_real_floor tube U
  let L : ℝ := 24 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * W ^ 2
  let M : ℝ := max 1 (max (64 * W) (2 * L / ε))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM64 : 64 * W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 2 * L / ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, rfl, zero_lt_one.trans_le hM1, hM64,
    fun i u h => hbase i u (htubeReady i u h), ?_⟩
  intro i hp z hdep hz hready hmargin hslope hheight
  have hu := (proxy_mem_starts' B hz).2
  have hpath := (A.test i).geometry.path_start.trans_lt hu
  have herr : (dependentTubeError B W).value z.re ≤ ε / 2 :=
    (hU z.re (hfloor i z.re hpath.le hready).le).le
  have h := htube i hp z hdep hz (htubeReady i z.re hready) hmargin (hM64.trans hslope) hheight
  have hden : 0 < 1 + precedingSlope (A.test i).path p hp z.re := by
    linarith only [hM1, hslope]
  have hcost : L / (1 + precedingSlope (A.test i).path p hp z.re) ≤ ε / 2 := by
    apply (div_le_iff₀ hden).mpr
    have hpay := (div_le_iff₀ hε).mp hMpay
    have hmono := mul_le_mul_of_nonneg_right hslope hε.le
    nlinarith only [hpay, hmono, hε]
  have hnorm : ‖B.logarithm i (previousLevel p hp) z -
      ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε := by
    change _ ≤ L / (1 + precedingSlope (A.test i).path p hp z.re) +
      (dependentTubeError B W).value z.re at h
    linarith only [h, hcost, herr]
  exact ⟨hnorm, coordinate_errors_le_of_norm_linear_remainder hnorm⟩

/-- Actual dependent preceding tubes are admitted and central for the
current coordinate, while both of their angular walls miss the closed
rectangle phase strip. Real and phase tolerances hold on the whole tube. -/
theorem exists_dependent_preceding_tube_geometry_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = dependentTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ), previousLevel p hp ∉ Set.range F.freeNode →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨central, Mc, hMcEq, hMc, _, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold_displayed B base hW (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, Mp, hMpEq, hMp, hMp64, hcentralReady, hprevious⟩ :=
    exists_dependent_preceding_tube_approximation_displayed B Q central hW.le hε
  let M : ℝ := max Mc Mp
  refine ⟨far, M, by simp only [M, hMcEq, hMpEq, dependentTubeSlope], hMp.trans_le (le_max_right _ _), hMp64.trans (le_max_right _ _),
    fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp z hdep hstart hready hmargin hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready)
    ((le_max_left _ _).trans hslope) hheight
  obtain ⟨_, hreal, hphase⟩ := hprevious i hp z hdep hz hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

/-- Every actual closed uncapped adjacent-free tube has the required real
and phase accuracy and is central for the current coordinate. Both angular
walls lie outside the rectangle phase strip, with no real Taylor margin. -/
theorem exists_uncapped_preceding_free_tube_geometry_displayed (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = closedTubeSlope W (Real.pi / 4) ∧ 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t next : Fin k) (gap : ℝ),
        F.freeNode t = previousLevel p hp → F.freeNode next = p → 0 ≤ gap →
        (∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            (gap : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ))) →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨central, M, hMEq, hM, hM16, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold_displayed B base hW
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, hcentralReady, hprevious⟩ :=
    exists_uncapped_preceding_free_tube_approximation B central hW.le hε
  refine ⟨far, M, hMEq, hM, hM16, fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp t next gap ht hnext hgap hrule z hstart hready hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready) hslope hheight
  obtain ⟨_, hreal, hphase⟩ := hprevious i hp t next gap ht hnext hgap hrule z hz hready hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

/-- The entire capped adjacent-free tube bound with explicit inverse-slope
quadratic error and one common vanishing remainder.
Source: 02-flags.tex:305–320, 426–447, 524–533; 03-separation.tex:959–977. -/
theorem exists_entire_capped_preceding_free_tube_bound_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ} (hW : 0 ≤ W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = capTubeBoundSlope W ∧ 0 < M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t next child : Fin k) (x₀ η : ℝ),
        F.freeNode t = previousLevel p hp → F.freeNode next = p → p ≤ F.freeNode child →
        0 < x₀ → 0 < η →
        (∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            entireCappedGap ((x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
              ((η : ℂ) * Complex.exp ((A.test i).path.freeLog w child))) →
        ∀ z : ℂ, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤
          4 * (2048 * Real.exp 2 + 32) * W ^ 2 /
            (1 + precedingSlope (A.test i).path p hp z.re) + (cappedFreeTubeError B W).value z.re := by
  obtain ⟨far, hbase, htaylor⟩ := exists_free_exp_quadratic_taylor_threshold Q base
  let K : ℝ := 2048 * Real.exp 2
  let M : ℝ := max 1 (64 * W * (K + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMwide : 64 * W * (K + 1) ≤ M := le_max_right _ _
  have hK : 1 ≤ K := by
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [K]
    nlinarith only [h]
  refine ⟨far, M, rfl, zero_lt_one.trans_le hM1, hbase, ?_⟩
  intro i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z hz hready hmargin hslope hheight
  let P := (A.test i).path
  let L := P.rate (F.freeNode child) z.re
  let x := exponentialGap x₀ P.anchor z.re
  let y := η * P.scale (F.freeNode child) z.re
  let g : ℝ := y * (1 - Real.exp (-(x / y)))
  let D : ℝ := x * Real.exp (-(x / y)) +
    y * (1 - (1 + x / y) * Real.exp (-(x / y))) * L
  let a := Complex.exp (Complex.I * (z.im : ℂ)) - 1
  let b := Complex.exp (P.freeLog z child) / ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) - 1
  let c : ℂ := entireCappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
    ((η : ℂ) * Complex.exp (P.freeLog z child))
  have hstart : (A.test i).geometry.commonStart < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hpath : P.start < z.re := (A.test i).geometry.path_start.trans_lt hstart
  have hprevious := rate_pos_of_proxy_mem B (previousLevel p hp) hz
  have hcurrent := rate_pos_of_proxy_mem B p hz
  have hLpositive : 0 < L := rate_pos_of_proxy_mem B (F.freeNode child) hz
  have hLcurrent : L ≤ P.rate p z.re := by
    rcases eq_or_lt_of_le hchild with heq | hlt
    · simpa only [L, ← heq] using (le_refl (P.rate p z.re))
    · exact ((A.test i).geometry.real_rate_order true p p (F.freeNode child) z.re
        (by rwa [(A.test i).geometry.common_start]) hlt).le
  have hLlower : Real.exp z.re ≤ L :=
    path_rate_ge_exp_of_common_start (A.test i).geometry (F.freeNode child) hstart
  have hLone : 1 ≤ L := (Real.one_le_exp (proxy_domain_exponential_width B hz).1.le).trans hLlower
  have hangle := tube_current_angle_le hprevious hcurrent hheight
  have hchildAngle := (mul_le_mul_of_nonneg_left hLcurrent (abs_nonneg z.im)).trans hangle
  have hden : 0 < 1 + precedingSlope P p hp z.re := by linarith only [hM1, hslope]
  have hsize : |z.im| * L ≤ 1 / (32 * (K + 1)) := by
    apply hchildAngle.trans
    apply (div_le_div_iff₀ hden (by positivity : 0 < 32 * (K + 1))).mpr
    nlinarith only [hMwide, hslope]
  have hownSmall : |z.im| * L ≤ 1 / 32 := hsize.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hK]))
  have hvL : |z.im| ≤ |z.im| * L := by
    nlinarith only [mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hLone)]
  have hunit : |z.im| ≤ 1 := by linarith only [hvL, hownSmall]
  have hownTube : |z.im| ≤ 1 / (32 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 32 * L)).mpr
    nlinarith only [hownSmall]
  have hradius : 1 / (32 * L) ≤ Real.exp (-z.re) / 32 := by
    calc
      _ = (1 / L) / 32 := by field_simp
      _ ≤ (1 / Real.exp z.re) / 32 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hLlower) (by norm_num)
      _ = _ := by rw [one_div, Real.exp_neg]
  have hownMargin : (A.test i).geometry.commonStart + 1 / (32 * L) < z.re :=
    (add_le_add le_rfl hradius).trans_lt hmargin
  have ha : ‖a - Complex.I * (z.im : ℂ)‖ ≤ z.im ^ 2 := by
    have hnorm : ‖Complex.I * (z.im : ℂ)‖ = |z.im| := by simp
    simpa only [a, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs]
      using Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (z.im : ℂ)) (hnorm ▸ hunit)
  have hraw := htaylor i child z hstart hready hownMargin hownTube
  have hb : ‖b - Complex.I * (z.im : ℂ) * (L : ℂ)‖ ≤ K * z.im ^ 2 * L ^ 2 :=
    norm_relative_scale_linear_remainder_le (Real.exp_pos _) hraw
  have hx : 0 < x := exponentialGap_pos hx₀ P.anchor z.re
  have hy : 0 < y := mul_pos hη (Real.exp_pos _)
  have hscalar := norm_entireCappedGap_linear_remainder_le hx hy hK hLone hsize ha hb
  change ‖entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
    Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤ (K + 32) * z.im ^ 2 * D * L at hscalar
  have hcapNorm : ‖c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤
      (K + 32) * z.im ^ 2 * D * L := by
    dsimp only [c]
    rw [entire_capped_free_inputs_relative P child x₀ η z]
    exact hscalar
  have hident := entire_capped_free_reference_and_rate P t next child hx₀ hη hrule hpath
  rw [ht, hnext] at hident
  have href : P.referenceLog (previousLevel p hp) z.re = P.referenceLog p z.re + g := hident.1
  have hrate : P.rate (previousLevel p hp) z.re = P.rate p z.re + D := hident.2
  have hDprevious : D ≤ P.rate (previousLevel p hp) z.re := by
    linarith only [hrate, hcurrent]
  have hpaid := mul_le_mul_of_nonneg_left
    (mul_le_mul hDprevious hLcurrent hLpositive.le hprevious.le)
    (show 0 ≤ (K + 32) * z.im ^ 2 by positivity)
  have hcapLe : ‖c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤
      (K + 32) * z.im ^ 2 * P.rate (previousLevel p hp) z.re * P.rate p z.re := by
    nlinarith only [hcapNorm, hpaid]
  have hquad := tube_quadratic_error_le (K := K + 32) (by positivity) hprevious hcurrent hheight
  change 6 * (K + 32) * z.im ^ 2 * P.rate (previousLevel p hp) z.re * P.rate p z.re ≤
    24 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) at hquad
  have hfactor : 24 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) =
      6 * (4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re)) := by ring
  rw [hfactor] at hquad
  have hcapBound : ‖c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤
      4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) := by
    nlinarith only [hcapLe, hquad]
  have hproxy := norm_proxy_free_logarithm_sub_freePath B t (Or.inr (by
    rw [ht]; dsimp only [previousLevel]; omega)) hz
  rw [ht] at hproxy
  have hretained := norm_retained_free_linear_remainder B next (by rw [hnext]) hz
  rw [hnext] at hretained
  have hangleWide : |z.im| * P.rate p z.re ≤ 2 * W := by
    have htotal := (le_div_iff₀ hprevious).mp hheight
    have hpreviousLt : previousLevel p hp < p := by
      change p.val - 1 < p.val
      omega
    have horder : P.rate p z.re ≤ P.rate (previousLevel p hp) z.re := by
      exact ((A.test i).geometry.real_rate_order true p (previousLevel p hp) p z.re
        (by rwa [(A.test i).geometry.common_start]) hpreviousLt).le
    exact (mul_le_mul_of_nonneg_left horder (abs_nonneg z.im)).trans htotal
  have hgeometry := mul_le_mul (A.geometry_error_bound i z.re ((A.test i).geometry_backstep.ge.trans hstart.le)) (add_le_add le_rfl hangleWide)
    (by positivity : 0 ≤ 1 + |z.im| * P.rate p z.re) (A.geometry_error.nonnegative z.re)
  have hrecursive : P.freeLog z t = P.freeLog z next + c :=
    hrule z (proxy_domain_subset_path B i hz)
  let q0 := B.logarithm i (previousLevel p hp) z - P.freeLog z t
  let q1 := P.freeLog z next - (P.referenceLog p z.re : ℂ) -
    Complex.I * (z.im : ℂ) * (P.rate p z.re : ℂ)
  let q2 := c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)
  have heq : B.logarithm i (previousLevel p hp) z - (P.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ) = q0 + q1 + q2 := by
    dsimp only [q0, q1, q2]
    rw [hrecursive, href, hrate]
    push_cast
    ring
  have hnorm : ‖B.logarithm i (previousLevel p hp) z - (P.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ‖q0‖ + ‖q1‖ + ‖q2‖ := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change ‖q0‖ ≤ B.error.value z.re at hproxy
  change ‖q1‖ ≤ (A.test i).geometry.error.value z.re * (1 + |z.im| * P.rate p z.re) at hretained
  change ‖q2‖ ≤ 4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) at hcapBound
  change ‖_‖ ≤ 4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) +
    (B.error.value z.re + (1 + 2 * |W|) * A.geometry_error.value z.re)
  rw [abs_of_nonneg hW]
  nlinarith only [hnorm, hproxy, hretained, hcapBound, hgeometry]

/-- One common threshold and slope cutoff give any prescribed coordinate
tolerance on every actual adjacent-free tube with the entire cap. This is the
entire-cap counterpart of `exists_capped_preceding_free_tube_approximation`:
the retained free-child exponential controls the capped preceding free
logarithm, and the cap's weighted rate is paid by the preceding rate. The
rational weights of the parallel sum are replaced by `A = x e^{-r}` and
`S = y (1 - (1 + r) e^{-r})` with `r = x / y`, so that `g = A + S` and
`g' = A + S Λ_k`; for relative input perturbations `a, b` of size at most
`1/32`, the remainder after `g + A a + S b` is at most `2 S |a - b|^2`.
Source: 02-flags.tex:305–320, 426–447, 524–533; 03-separation.tex:959–977. -/
theorem exists_entire_capped_preceding_free_tube_approximation_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = cappedApproxSlope W ε ∧ 0 < M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t next child : Fin k) (x₀ η : ℝ),
        F.freeNode t = previousLevel p hp → F.freeNode next = p → p ≤ F.freeNode child →
        0 < x₀ → 0 < η →
        (∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            entireCappedGap ((x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
              ((η : ℂ) * Complex.exp ((A.test i).path.freeLog w child))) →
        ∀ z : ℂ, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε := by
  obtain ⟨tube, Mt, hMtEq, _, hbase, htube⟩ :=
    exists_entire_capped_preceding_free_tube_bound_displayed B Q base hW
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((cappedFreeTubeError B W).tends_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨far, htubeReady, hfloor⟩ := exists_coupled_threshold_real_floor tube U
  let L : ℝ := 4 * (2048 * Real.exp 2 + 32) * W ^ 2
  let M : ℝ := max Mt (max 1 (2 * L / ε))
  have hMt : Mt ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 2 * L / ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, by simp only [M, L, hMtEq, cappedApproxSlope], zero_lt_one.trans_le hM1, fun i u h => hbase i u (htubeReady i u h), ?_⟩
  intro i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z hz hready hmargin hslope hheight
  have hpath : (A.test i).path.start < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    exact path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have herr : (cappedFreeTubeError B W).value z.re ≤ ε / 2 :=
    (hU z.re (hfloor i z.re hpath.le hready).le).le
  have h := htube i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z hz
    (htubeReady i z.re hready) hmargin (hMt.trans hslope) hheight
  have hden : 0 < 1 + precedingSlope (A.test i).path p hp z.re := by
    linarith only [hM1, hslope]
  have hcost : L / (1 + precedingSlope (A.test i).path p hp z.re) ≤ ε / 2 := by
    apply (div_le_iff₀ hden).mpr
    have hpay := (div_le_iff₀ hε).mp hMpay
    have hmono := mul_le_mul_of_nonneg_right hslope hε.le
    nlinarith only [hpay, hmono, hε]
  have hnorm : ‖B.logarithm i (previousLevel p hp) z -
      ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε := by
    change _ ≤ L / (1 + precedingSlope (A.test i).path p hp z.re) +
      (cappedFreeTubeError B W).value z.re at h
    linarith only [h, hcost, herr]
  exact ⟨hnorm, coordinate_errors_le_of_norm_linear_remainder hnorm⟩

/-- Every actual closed adjacent-free tube with the entire cap has the
required real and phase accuracy and is central for the current coordinate.
Both angular walls lie outside the rectangle phase strip.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977. -/
theorem exists_entire_capped_preceding_free_tube_geometry_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = cappedTubeSlope W ε ∧ 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t next child : Fin k) (x₀ η : ℝ),
        F.freeNode t = previousLevel p hp → F.freeNode next = p → p ≤ F.freeNode child →
        0 < x₀ → 0 < η →
        (∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            entireCappedGap ((x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
              ((η : ℂ) * Complex.exp ((A.test i).path.freeLog w child))) →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨central, Mc, hMcEq, _, hMc16, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold_displayed B base hW
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, Mp, hMpEq, hMp, hcentralReady, hprevious⟩ :=
    exists_entire_capped_preceding_free_tube_approximation_displayed B Q central hW.le hε
  let M : ℝ := max Mc Mp
  refine ⟨far, M, by simp only [M, hMcEq, hMpEq, cappedTubeSlope], hMp.trans_le (le_max_right _ _), hMc16.trans (le_max_left _ _),
    fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z hstart hready hmargin hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready)
    ((le_max_left _ _).trans hslope) hheight
  obtain ⟨_, hreal, hphase⟩ := hprevious i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z
    hz hready hmargin ((le_max_right _ _).trans hslope) hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

/-- Every actual closed boundary-free tube is admitted and central for
the current coordinate, with both angular walls outside the phase strip. -/
theorem exists_boundary_preceding_free_tube_geometry_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = closedTubeSlope W (Real.pi / 4) ∧ 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t terminal : Fin k) (depth : ℕ) (x₀ : ℝ),
        F.freeNode t = previousLevel p hp → depth ≤ m → 0 < x₀ →
        (∀ w ∈ (A.test i).path.domain, (A.test i).path.freeLog w t =
          ((Complex.exp^[depth]) (Complex.exp ((A.test i).path.freeLog w terminal) ^ 2)) ^ 2 +
            (x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ))) →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨central, M, hMEq, hM, hM16, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold_displayed B base hW
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, hcentralReady, hprevious⟩ :=
    exists_boundary_preceding_free_tube_approximation B Q central hW.le hε
  refine ⟨far, M, hMEq, hM, hM16, fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp t terminal depth x₀ ht hdepth hx₀ hrule z hstart hready hmargin hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready) hslope hheight
  obtain ⟨_, hreal, hphase⟩ :=
    hprevious i hp t terminal depth x₀ ht hdepth hx₀ hrule z hz hready hmargin hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

/-- A single permitted threshold and slope cutoff work for every original
free-node rule, including families whose recursion branch varies. The
source rule supplies the adjacent indices and the finite tower-depth bound. -/
theorem exists_preceding_free_tube_geometry_of_rule_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = freeTubeSlope W ε ∧ 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t : Fin k) (seq : FlagSequence F) (q : ℕ)
        (backstep : ℝ) (tuning : Fin k → ℝ),
        F.freeNode t = previousLevel p hp →
        FreeNodeRule seq q (A.test i).path backstep tuning t →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨uncapped, Mu, hMuEq, hMu, hMu16, hbase, huncapped⟩ :=
    exists_uncapped_preceding_free_tube_geometry_displayed B base hW hε hεW
  obtain ⟨capped, Mc, hMcEq, _, _, huncappedReady, hcapped⟩ :=
    exists_entire_capped_preceding_free_tube_geometry_displayed B Q uncapped hW hε hεW
  obtain ⟨far, Mb, hMbEq, _, _, hcappedReady, hboundary⟩ :=
    exists_boundary_preceding_free_tube_geometry_displayed B Q capped hW hε hεW
  let M := max Mu (max Mc Mb)
  have hUM : Mu ≤ M := le_max_left _ _
  have hCM : Mc ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBM : Mb ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, by simp only [M, hMuEq, hMcEq, hMbEq, freeTubeSlope], hMu.trans_le hUM, hMu16.trans hUM,
    fun i u h => hbase i u (huncappedReady i u (hcappedReady i u h)), ?_⟩
  intro i hp t seq q backstep tuning ht hrule z hstart hready hmargin hslope hheight
  have htval : (F.freeNode t).val = p.val - 1 := congrArg Fin.val ht
  rcases hrule with hlast | hadjacent | hboundaryRule
  · have hlastIndex := hlast.1
    have hpLast := p.isLt
    omega
  · obtain ⟨next, hnextIndex, hcases⟩ := hadjacent
    have hnext : F.freeNode next = p := by
      apply Fin.ext
      omega
    rcases hcases with huncappedRule | hcappedRule
    · obtain ⟨_, hgap, _, hidentity⟩ := huncappedRule
      exact huncapped i hp t next _ ht hnext hgap.le hidentity z hstart
        (huncappedReady i z.re (hcappedReady i z.re hready)) (hUM.trans hslope) hheight
    · obtain ⟨d, child, howner, hη, _, _, _, _, hx₀, hidentity⟩ := hcappedRule
      let gap := Real.log (seq.scale q (F.freeNode t)) - Real.log (seq.scale q (F.freeNode next))
      let y₀ := tuning t * seq.scale q (F.freeNode child)
      let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
      have hchild : p ≤ F.freeNode child := by
        have horder := howner.2.2.1
        change (F.freeNode t).val < (F.freeNode child).val at horder
        change p.val ≤ (F.freeNode child).val
        omega
      have hcapIdentity : ∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            entireCappedGap ((x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
              ((tuning t : ℂ) * Complex.exp ((A.test i).path.freeLog w child)) := by
        intro w hw
        exact hidentity w hw
      exact hcapped i hp t next child x₀ (tuning t) ht hnext hchild hx₀ hη hcapIdentity z hstart
        (hcappedReady i z.re hready) hmargin (hCM.trans hslope) hheight
  · obtain ⟨length, chain, terminal, _, _, _, hchain, hx₀, _, hidentity⟩ := hboundaryRule
    have hdepth : length - 1 ≤ m := by
      have hbound := (leading_chain_order_and_length chain hchain).2
      omega
    exact hboundary i hp t terminal (length - 1) _ ht hdepth hx₀ hidentity z hstart hready hmargin
      (hBM.trans hslope) hheight

theorem exists_preceding_tube_geometry_of_admissible_displayed (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ), PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨farDep, MDep, hMDepEq, hMDep, hMDep64, hbase, hdep⟩ :=
    exists_dependent_preceding_tube_geometry_displayed B Q base hW hε hεW
  obtain ⟨farFree, MFree, hMFreeEq, _, _, _, hfree⟩ :=
    exists_preceding_free_tube_geometry_of_rule_displayed B Q farDep hW hε hεW
  let far := combineCoupledFarThreshold farDep farFree
  let M := max MDep MFree
  have hDepM : MDep ≤ M := le_max_left _ _
  have hFreeM : MFree ≤ M := le_max_right _ _
  refine ⟨far, M, by simp only [M, hMDepEq, hMFreeEq, admissibleTubeSlope], hMDep.trans_le hDepM, hMDep64.trans hDepM, ?_, ?_⟩
  · intro i u hready
    exact hbase i u (combineCoupledFarThreshold_ready hready).1
  · intro i hp z hadmissible hstart hready hmargin hslope hheight
    have hboth := combineCoupledFarThreshold_ready hready
    rcases hadmissible with hdependent | ⟨t, seq, q, backstep, tuning, ht, hrule⟩
    · exact hdep i hp z hdependent hstart hboth.1 hmargin (hDepM.trans hslope) hheight
    · exact hfree i hp t seq q backstep tuning ht hrule z hstart hboth.2 hmargin
        (hFreeM.trans hslope) hheight

#print axioms exists_proxy_closed_tube_central_threshold_displayed
#print axioms exists_dependent_preceding_tube_approximation_displayed
#print axioms exists_dependent_preceding_tube_geometry_displayed
#print axioms exists_uncapped_preceding_free_tube_geometry_displayed
#print axioms exists_entire_capped_preceding_free_tube_bound_displayed
#print axioms exists_entire_capped_preceding_free_tube_approximation_displayed
#print axioms exists_entire_capped_preceding_free_tube_geometry_displayed
#print axioms exists_boundary_preceding_free_tube_geometry_displayed
#print axioms exists_preceding_free_tube_geometry_of_rule_displayed
#print axioms exists_preceding_tube_geometry_of_admissible_displayed

end Hilbert16.CleanRoom
