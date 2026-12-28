import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WideRectangleUpgrade.DependentTubes
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.UncappedFreeTube
/-!
The uncapped adjacent-free recursion gives arbitrary coordinate accuracy
on every fixed-width preceding tube under one common numerical threshold.
The closed tubes are central for the current coordinate, and their angular
walls miss the inner phase strip. The exact free recursion is retained.
Source: §2, lines 299–305; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.BoundedSlopeSuppression
open Hilbert16.PackageProofs.SourceEnvelope (path_start_lt_of_coupledDomain_mem)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_domain_exponential_width)
open Hilbert16.PackageProofs.SourceRatios (path_rate_ge_exp_of_common_start)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common threshold gives any coordinate tolerance on every actual
uncapped adjacent-free tube. Its exponential width removes the unit-height
restriction, without a real Taylor margin or a preceding-slope cutoff. -/
theorem exists_uncapped_preceding_free_tube_approximation (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W ε : ℝ} (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t next : Fin k) (gap : ℝ),
        F.freeNode t = previousLevel p hp → F.freeNode next = p → 0 ≤ gap →
        (∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            (gap : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ))) →
        ∀ z : ℂ, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε := by
  have hwidth : Tendsto (fun u : ℝ => A.commonBound * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A.commonBound
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (((uncappedFreeTubeError B W).tends_zero.eventually (gt_mem_nhds hε)).and
      (hwidth.eventually (gt_mem_nhds zero_lt_one)))
  obtain ⟨far, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base U
  refine ⟨far, hbase, ?_⟩
  intro i hp t next gap ht hnext hgap hrule z hz hready hheight
  have hpath : (A.test i).path.start < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    exact path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have hcontrol := hU z.re (hfloor i z.re hpath.le hready).le
  have hunit : |z.im| ≤ 1 := (proxy_domain_exponential_width B hz).2.trans hcontrol.2.le
  have hnorm := (norm_uncapped_preceding_free_linear_remainder B hp t next ht hnext
    hgap hW hrule hz hunit hheight).trans hcontrol.1.le
  exact ⟨hnorm, coordinate_errors_le_of_norm_linear_remainder hnorm⟩

/-- Every actual closed uncapped adjacent-free tube has the required real
and phase accuracy and is central for the current coordinate. Both angular
walls lie outside the rectangle phase strip, with no real Taylor margin. -/
theorem exists_uncapped_preceding_free_tube_geometry (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 16 * W ≤ M ∧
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
  obtain ⟨central, M, hM, hM16, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold B base hW
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, hcentralReady, hprevious⟩ :=
    exists_uncapped_preceding_free_tube_approximation B central hW.le hε
  refine ⟨far, M, hM, hM16, fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp t next gap ht hnext hgap hrule z hstart hready hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready) hslope hheight
  obtain ⟨_, hreal, hphase⟩ := hprevious i hp t next gap ht hnext hgap hrule z hz hready hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

end Hilbert16.PackageProofs.WideRectangleUpgrade
