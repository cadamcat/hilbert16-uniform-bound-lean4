import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.WeightedMaximum.ProxyPhaseStrip
/-!
# Raw packet estimates on the preceding fringe

The selected outer formula has empty normalization. Large preceding slopes
place the whole preceding fringe inside the current central region, so the
central suppression transfers to that same raw packet on a common threshold.
Source: 03-separation.tex:901–981,1396–1407.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.BoundedSlopeSuppression
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.WideRectangleUpgrade

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On the requested preceding fringe in the forward window the proxy family's value
is exactly the original raw packet at the selected prefix.
Source: 03-separation.tex:91–112,270–294,321–433. -/
theorem proxyValue_eq_raw_on_precedingFringe (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    B.value i z = ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  have hint := Hilbert16.PackageProofs.SourceRatios.precedingFringeTargets_mem_outer_interior B hp hz
  have hzc := (B.narrowing i).coupled_subset sign hz.1
  rw [B.value_on i sign hz.1, (G.packet i sign).interior_identity p le_rfl z hint hzc hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
    ⟨hint.1, (Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _ hzc).le⟩
  exact Hilbert16.PackageProofs.CoupledGrowth.outer_formula_jet_nil_eq_raw (E i) sign p ell
    ((G.packet i sign).piece p le_rfl)
    ⟨hint.1, (G.packet i sign).piece_domain p le_rfl z ⟨hbelow, hwin⟩
      (fun h => absurd h (lt_irrefl p))⟩

/-- The supplied bounded-slope suppression already controls the actual
raw target, with unchanged common constants and threshold. -/
theorem exists_bounded_slope_raw_suppression (B : CoupledProxyFamily G)
    (boundedFringe : ∀ M : ℝ, 0 < M → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
          (A.test i).workingAnchor ≤ z.re → H.threshold.Ready (A.test i).path z.re →
          precedingSlope (A.test i).path p hp z.re ≤ M →
          ‖B.value i z‖ ≤ K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re))
    {M : ℝ} (hM : 0 < M) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, c, hK, hc, far, hbound⟩ := boundedFringe M hM
  refine ⟨K, c, hK, hc, far, ?_⟩
  intro i sign hp z hz hanchor hready hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hready⟩]
  exact hbound i sign hp z hz hanchor hready hslope

/-- Small absolute errors and a large preceding rate ratio make every
preceding-fringe target central for the current logarithm. -/
theorem precedingFringeTargets_central_of_large_slope (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp)
    (hgeometry : (A.test i).geometry.error.value z.re ≤ 1)
    (hproxy : B.error.value z.re ≤ Real.pi / 8)
    (hslope : max 1 (16 * A.commonBound / Real.pi) ≤
      precedingSlope (A.test i).path p hp z.re) :
    z ∈ centralCoupledTargets B i := by
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hpRate := rate_pos_of_proxy_mem B p hdom
  have hprevRate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hwidth := (A.test i).geometry.angular_width sign (previousLevel p hp) z hz.2.1.1
  have hwidthmul : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ A.commonBound :=
    ((le_div_iff₀ hprevRate).mp hwidth).trans (A.geometry_bound i)
  let M := max 1 (16 * A.commonBound / Real.pi)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hratio := (le_div_iff₀ hpRate).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at hratio
  have hangle : M * (|z.im| * (A.test i).path.rate p z.re) ≤ A.commonBound := by
    have h := mul_le_mul_of_nonneg_left hratio (abs_nonneg z.im)
    have hnonneg := mul_nonneg (abs_nonneg z.im) hpRate.le
    dsimp only [M]
    nlinarith only [h, hwidthmul, hnonneg]
  have hconstant : A.commonBound / M ≤ Real.pi / 16 := by
    have h := (div_le_iff₀ Real.pi_pos).mp (le_max_right 1 (16 * A.commonBound / Real.pi))
    apply (div_le_iff₀ hM).mpr
    dsimp only [M]
    nlinarith only [h]
  have htheta : |z.im| * (A.test i).path.rate p z.re ≤ Real.pi / 16 :=
    ((le_div_iff₀ hM).mpr (by simpa only [mul_comm] using hangle)).trans hconstant
  have happrox := Hilbert16.PackageProofs.WeightedMaximum.proxy_logarithm_angular_imaginary B le_rfl hdom hgeometry
  have htriangle : |(B.logarithm i p z).im| ≤
      |(B.logarithm i p z).im - z.im * (A.test i).path.rate p z.re| +
        |z.im| * (A.test i).path.rate p z.re := by
    calc
      _ = |((B.logarithm i p z).im - z.im * (A.test i).path.rate p z.re) +
          z.im * (A.test i).path.rate p z.re| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hpRate])
  have hpaid := mul_le_mul_of_nonneg_right hgeometry
    (mul_nonneg (abs_nonneg z.im) hpRate.le)
  refine ⟨hdom, ?_⟩
  nlinarith only [happrox, htriangle, hpaid, htheta, hproxy]

/-- One common numerical threshold supplies central admission of all
large-slope preceding-fringe targets, preserving any prescribed base. -/
theorem exists_precedingFringe_central_threshold (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) :
    ∃ M : ℝ, 0 < M ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re → z ∈ centralCoupledTargets B i := by
  obtain ⟨geometryFar, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  have hpi : 0 < Real.pi / 8 := div_pos Real.pi_pos (by norm_num)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds hpi))
  obtain ⟨far, hgeometryReady, hfloor⟩ := exists_coupled_threshold_real_floor geometryFar U
  refine ⟨max 1 (16 * A.commonBound / Real.pi), zero_lt_one.trans_le (le_max_left _ _),
    far, fun i u h => hbase i u (hgeometryReady i u h), ?_⟩
  intro i sign hp z hz hready hslope
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hstart := (A.test i).geometry.path_start.trans_lt (original_commonStart_lt_of_proxy_mem B hdom)
  apply precedingFringeTargets_central_of_large_slope B hp hz
    (hgeometry i z.re (hgeometryReady i z.re hready)
      (original_commonStart_lt_of_proxy_mem B hdom)).1 ?_ hslope
  exact (hU z.re (hfloor i z.re hstart.le hready).le).le

/-- The supplied central large-slope bound applies to the actual raw
packet throughout the preceding fringe. This retains its smaller
double-exponential scale before the rectangle upgrade. -/
theorem exists_large_slope_raw_suppression (B : CoupledProxyFamily G)
    (precision slopeThreshold : ℝ) (centralFar : CoupledFarThreshold G)
    (centralBound : ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
      (A.test i).workingAnchor ≤ z.re → centralFar.threshold.Ready (A.test i).path z.re →
      slopeThreshold ≤ precedingSlope (A.test i).path p hp z.re →
      ‖B.value i z‖ ≤ Real.exp
        (-Real.exp (precision * (A.test i).path.referenceLog (previousLevel p hp) z.re))) :
    ∃ M : ℝ, 0 < M ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          Real.exp (-Real.exp
            (precision * (A.test i).path.referenceLog (previousLevel p hp) z.re)) := by
  obtain ⟨M, hM, far, hready, hcentral⟩ := exists_precedingFringe_central_threshold B centralFar
  refine ⟨max M slopeThreshold, hM.trans_le (le_max_left _ _), far, ?_⟩
  intro i sign hp z hz hanchor hfar hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hfar⟩]
  exact centralBound i hp z (hcentral i sign hp z hz hfar ((le_max_left _ _).trans hslope))
    hanchor (hready i z.re hfar) ((le_max_right _ _).trans hslope)

end Hilbert16.PackageProofs.WideRectangleUpgrade
