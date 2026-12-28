import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DependentTube
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.ProxyPhaseStrip
import Hilbert16.Separation.SideWidth
/-!
Closed preceding-rate tubes lie inside the actual proxy domain at large
slopes. Their retained-current angles are uniformly central. For a
dependent preceding coordinate, its two angular walls lie outside the
closed phase strip used by the rectangle pullback.
Source: §3, lines 959–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The current physical angle on a preceding-rate tube is divided by
the exact total rate ratio, one plus the relative rate difference. -/
theorem tube_current_angle_le {W v a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hheight : |v| ≤ 2 * W / a) :
    |v| * b ≤ 2 * W / (1 + (a - b) / b) := by
  have hden : 1 + (a - b) / b = a / b := by field_simp; ring
  calc
    _ ≤ (2 * W / a) * b := mul_le_mul_of_nonneg_right hheight hb.le
    _ = _ := by rw [hden]; field_simp

/-- A small absolute phase error forces a tube wall outside the closed
inner phase strip, for either sign of its physical height. -/
theorem abs_phase_gt_of_tube_wall {v rate Y W ε : ℝ} (hrate : 0 < rate)
    (hε : ε < W) (hwall : |v| = 2 * W / rate) (hphase : |Y - v * rate| ≤ ε) : W < |Y| := by
  have hmodel : |v * rate| = 2 * W := by
    rw [abs_mul, abs_of_pos hrate, hwall, div_mul_cancel₀ _ hrate.ne']
  have htriangle := abs_add_le (v * rate - Y) Y
  rw [sub_add_cancel, abs_sub_comm, hmodel] at htriangle
  linarith only [htriangle, hphase, hε]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A wider open tube admits the entire desired closed tube, including
both angular walls, into the actual full proxy domain. -/
theorem mem_proxy_domain_of_closed_preceding_rate_tube (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} (hW : 0 < W) {z : ℂ}
    (hstart : (B.narrowing i).geometry.commonStart < z.re)
    (hsides : ∀ sign, 1 / (4 * (A.test i).path.rate p z.re) ≤
      (((B.narrowing i).geometry.room sign p).side z.re))
    (hslope : 16 * W ≤ precedingSlope (A.test i).path p hp z.re)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    z ∈ B.domain i := by
  have hprevious := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re
    (by rwa [(B.narrowing i).geometry.common_start])
  have hwide : |z.im| < 2 * (2 * W) / (A.test i).path.rate (previousLevel p hp) z.re :=
    hheight.trans_lt ((div_lt_div_iff_of_pos_right hprevious).mpr (by linarith only [hW]))
  exact mem_proxy_domain_of_preceding_rate_tube B hp (by linarith only [hW]) hstart hsides
    (by linarith only [hslope]) hwide

/-- The actual current proxy phase is small throughout a preceding tube,
independently of whether the preceding coordinate is free or dependent. -/
theorem proxy_current_phase_le_on_preceding_tube (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} {z : ℂ} (hz : z ∈ B.domain i)
    (hgeometry : (A.test i).geometry.error.value z.re ≤ 1)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    |(B.logarithm i p z).im| ≤ 4 * W / (1 + precedingSlope (A.test i).path p hp z.re) +
      B.error.value z.re := by
  have hcurrent := rate_pos_of_proxy_mem B p hz
  have hprevious := rate_pos_of_proxy_mem B (previousLevel p hp) hz
  have hangle := tube_current_angle_le hprevious hcurrent hheight
  have happrox := proxy_logarithm_angular_imaginary B le_rfl hz hgeometry
  have htriangle := abs_add_le ((B.logarithm i p z).im - z.im * (A.test i).path.rate p z.re)
    (z.im * (A.test i).path.rate p z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos hcurrent] at htriangle
  have hpaid := mul_le_mul_of_nonneg_right hgeometry (mul_nonneg (abs_nonneg z.im) hcurrent.le)
  have htotal : |(B.logarithm i p z).im| ≤
      2 * (|z.im| * (A.test i).path.rate p z.re) + B.error.value z.re := by
    nlinarith only [happrox, htriangle, hpaid]
  have hdouble := mul_le_mul_of_nonneg_left hangle (by norm_num : (0 : ℝ) ≤ 2)
  have h := htotal.trans (add_le_add hdouble le_rfl)
  exact h.trans_eq (by dsimp only [precedingSlope, precedingGapSpeed]; ring)

/-- One permitted common threshold and slope cutoff include every closed
preceding tube and make its current proxy phase as small as requested.
No preceding-coordinate type or Taylor start margin is required. -/
theorem exists_proxy_closed_tube_central_threshold (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W θ : ℝ} (hW : 0 < W) (hθ : 0 < θ) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 16 * W ≤ M ∧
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
  refine ⟨far, M, zero_lt_one.trans_le hM1, hM16,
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

/-- Actual dependent preceding tubes are admitted and central for the
current coordinate, while both of their angular walls miss the closed
rectangle phase strip. Real and phase tolerances hold on the whole tube. -/
theorem exists_dependent_preceding_tube_geometry (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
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
  obtain ⟨central, Mc, hMc, _, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold B base hW (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, Mp, hMp, hMp64, hcentralReady, hprevious⟩ :=
    exists_dependent_preceding_tube_approximation B Q central hW.le hε
  let M : ℝ := max Mc Mp
  refine ⟨far, M, hMp.trans_le (le_max_right _ _), hMp64.trans (le_max_right _ _),
    fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp z hdep hstart hready hmargin hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready)
    ((le_max_left _ _).trans hslope) hheight
  obtain ⟨_, hreal, hphase⟩ := hprevious i hp z hdep hz hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

end Hilbert16.Separation

#print axioms Hilbert16.Separation.tube_current_angle_le
#print axioms Hilbert16.Separation.abs_phase_gt_of_tube_wall
#print axioms Hilbert16.Separation.mem_proxy_domain_of_closed_preceding_rate_tube
#print axioms Hilbert16.Separation.proxy_current_phase_le_on_preceding_tube
#print axioms Hilbert16.Separation.exists_proxy_closed_tube_central_threshold
#print axioms Hilbert16.Separation.exists_dependent_preceding_tube_geometry
