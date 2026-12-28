import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.DependentLogTaylor
/-!
# Approximation on dependent preceding tubes

The retained-rate quadratic estimate is divided by the exact total rate
ratio. A single finite threshold and slope cutoff give every prescribed
coordinate tolerance throughout each admitted dependent preceding tube.
Source: 03-separation.tex:959–981.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.BoundedSlopeSuppression
open scoped Topology BigOperators

/-- The exact tube quadratic cost has denominator one plus the relative
rate difference, rather than the relative difference itself. -/
theorem tube_weighted_quadratic_error_le {K W v a b : ℝ} (hK : 0 ≤ K)
    (ha : 0 < a) (hb : 0 < b) (hheight : |v| ≤ 2 * W / a) :
    K * v ^ 2 * a * b ≤ 4 * K * W ^ 2 / (1 + (a - b) / b) := by
  have hden : 1 + (a - b) / b = a / b := by field_simp; ring
  have hsquare : v ^ 2 ≤ (2 * W / a) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hheight 2
  calc
    _ = (K * a * b) * v ^ 2 := by ring
    _ ≤ (K * a * b) * (2 * W / a) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = _ := by rw [hden]; field_simp; ring

/-- A complex linear remainder bounds the real reference error and the
absolute imaginary phase error, including at height zero. -/
theorem coordinate_errors_le_of_norm_linear_remainder {w : ℂ} {f v rate ε : ℝ}
    (h : ‖w - (f : ℂ) - Complex.I * (v : ℂ) * (rate : ℂ)‖ ≤ ε) :
    |w.re - f| ≤ ε ∧ |w.im - v * rate| ≤ ε := by
  constructor
  · simpa using (Complex.abs_re_le_norm _).trans h
  · simpa using (Complex.abs_im_le_norm _).trans h

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The whole closed preceding tube lies strictly inside the retained
Taylor strip once its relative rate ratio exceeds the common cutoff. -/
theorem preceding_tube_height_lt_retained_radius (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} (hW : 0 ≤ W) {z : ℂ} (hz : z ∈ B.domain i)
    (hslope : 64 * W ≤ precedingSlope (A.test i).path p hp z.re)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    |z.im| < 1 / (32 * (A.test i).path.rate p z.re) := by
  have hprev := rate_pos_of_proxy_mem B (previousLevel p hp) hz
  have hcurrent := rate_pos_of_proxy_mem B p hz
  have hratio := (le_div_iff₀ hcurrent).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at hratio
  apply hheight.trans_lt
  apply (div_lt_div_iff₀ hprev (by positivity : 0 < 32 * (A.test i).path.rate p z.re)).mpr
  nlinarith only [hratio, hcurrent]

/-- Actual admitted dependent tubes have uniformly small real and phase
errors on one common far threshold and one common slope cutoff. -/
theorem exists_dependent_preceding_tube_approximation (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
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
  obtain ⟨tube, hbase, htube⟩ := exists_dependent_proxy_quadratic_taylor_threshold B Q base
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨far, htubeReady, hfloor⟩ := exists_coupled_threshold_real_floor tube U
  let L : ℝ := 4 * dependentTaylorConstant A * W ^ 2
  let M : ℝ := max 1 (max (64 * W) (2 * L / ε))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM64 : 64 * W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 2 * L / ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, zero_lt_one.trans_le hM1, hM64,
    fun i u h => hbase i u (htubeReady i u h), ?_⟩
  intro i hp z hdep hz hready hmargin hslope hheight
  have hpath := (A.test i).geometry.path_start.trans_lt (original_commonStart_lt_of_proxy_mem B hz)
  have herr : B.error.value z.re ≤ ε / 2 := (hU z.re (hfloor i z.re hpath.le hready).le).le
  have hsmall := preceding_tube_height_lt_retained_radius B hp hW hz (hM64.trans hslope) hheight
  have hindex : p.val ≤ (previousLevel p hp).val + 1 := by dsimp only [previousLevel]; omega
  have h := htube i (previousLevel p hp) hp z hindex hdep hz
    (htubeReady i z.re hready) hmargin hsmall
  have hquad := tube_weighted_quadratic_error_le (dependentTaylorConstant_positive (A := A)).le
    (rate_pos_of_proxy_mem B (previousLevel p hp) hz) (rate_pos_of_proxy_mem B p hz) hheight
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
    change dependentTaylorConstant A * z.im ^ 2 * (A.test i).path.rate (previousLevel p hp) z.re *
      (A.test i).path.rate p z.re ≤ L / (1 + precedingSlope (A.test i).path p hp z.re) at hquad
    linarith only [h, hquad, hcost, herr]
  exact ⟨hnorm, coordinate_errors_le_of_norm_linear_remainder hnorm⟩

end Hilbert16.PackageProofs.WideRectangleUpgrade
