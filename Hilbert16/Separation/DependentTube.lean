import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.ProxyScaleTaylor
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.RemainderOscillation
/-!
Dependent preceding logarithms have quantitative real and phase control
on their wider rate-scaled tubes. A common vanishing modulus pays all
background and absolute proxy errors. A sufficiently large common slope
cutoff then gives any prescribed coordinate tolerance.
Source: §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The exact tube quadratic cost has denominator one plus the relative
rate difference, rather than the relative difference itself. -/
theorem tube_quadratic_error_le {K W v a b : ℝ} (hK : 0 ≤ K)
    (ha : 0 < a) (hb : 0 < b) (hheight : |v| ≤ 2 * W / a) :
    6 * K * v ^ 2 * a * b ≤ 24 * K * W ^ 2 / (1 + (a - b) / b) := by
  have hden : 1 + (a - b) / b = a / b := by field_simp; ring
  have hsquare : v ^ 2 ≤ (2 * W / a) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hheight 2
  calc
    _ = (6 * K * a * b) * v ^ 2 := by ring
    _ ≤ (6 * K * a * b) * (2 * W / a) ^ 2 :=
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

/-- One common vanishing modulus pays weighted Taylor errors, the finite
coefficient mass, and background errors on every preceding tube. -/
noncomputable def dependentTubeError (B : CoupledProxyFamily G) (W : ℝ) : VanishingModulus where
  value u := 12 * |W| * (rawScaleTaylorError A).value u +
    (∑ r, ∑ l, |F.coefficient r l|) * B.error.value u +
    (2 * |W| * A.commonBound) * Real.exp (-u) + (remainderBackgroundError B).value u
  nonnegative u := by
    have hA := A.commonBound_positive
    have hraw := (rawScaleTaylorError A).nonnegative u
    have hproxy := B.error.nonnegative u
    have hbg := (remainderBackgroundError B).nonnegative u
    have hmass : 0 ≤ ∑ r, ∑ l, |F.coefficient r l| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
    positivity
  tends_zero := by
    simpa only [mul_zero, add_zero] using
      ((((rawScaleTaylorError A).tends_zero.const_mul (12 * |W|)).add
        (B.error.tends_zero.const_mul (∑ r, ∑ l, |F.coefficient r l|))).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * |W| * A.commonBound))).add
        (remainderBackgroundError B).tends_zero

private theorem proxy_mem_starts (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) :
    (B.narrowing i).geometry.commonStart < z.re ∧ (A.test i).geometry.commonStart < z.re := by
  obtain ⟨sign, hsign⟩ := hz
  have hold := (B.narrowing i).coupled_subset sign hsign
  obtain ⟨j, _, hband, _⟩ := hsign
  obtain ⟨a, _, horiginal, _⟩ := hold
  exact ⟨by simpa only [(B.narrowing i).geometry.common_start] using hband.1,
    by simpa only [(A.test i).geometry.common_start] using horiginal.1⟩

/-- Actual dependent preceding logarithms are close to their real linear
model on the whole wider tube. The quadratic term is explicit and the
remaining error tends uniformly to zero over the family. -/
theorem exists_dependent_preceding_tube_bound (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ} (hW : 0 ≤ W) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ), previousLevel p hp ∉ Set.range F.freeNode →
        z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        64 * W ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤
          24 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * W ^ 2 /
            (1 + precedingSlope (A.test i).path p hp z.re) + (dependentTubeError B W).value z.re := by
  obtain ⟨far, hbase, htaylor⟩ := exists_proxy_dependent_quadratic_taylor_threshold B Q base
  refine ⟨far, hbase, ?_⟩
  intro i hp z hdep hz hready hmargin hslope hheight
  obtain ⟨hstart, hu⟩ := proxy_mem_starts B hz
  have hsmall := preceding_tube_height_le_disk_center_height B hp hstart hslope hheight
  have hindex : p.val ≤ (previousLevel p hp).val + 1 := by dsimp only [previousLevel]; omega
  have hlinear := htaylor i (previousLevel p hp) z hindex hdep hz hready hmargin hsmall
  have hprevious := (A.test i).geometry.rates_positive true (previousLevel p hp) z.re
    (by rwa [(A.test i).geometry.common_start])
  have hcurrent := (A.test i).geometry.rates_positive true p z.re
    (by rwa [(A.test i).geometry.common_start])
  have hK : 0 ≤ (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2) := by positivity
  have hquad := tube_quadratic_error_le hK hprevious hcurrent hheight
  have hprod := (le_div_iff₀ hprevious).mp hheight
  have hweighted := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) ((rawScaleTaylorError A).nonnegative z.re))
  have hmass : (∑ l, |F.coefficient (previousLevel p hp) l|) ≤ ∑ r, ∑ l, |F.coefficient r l| :=
    Finset.single_le_sum
      (f := fun r : Fin m => ∑ l : Fin m, |F.coefficient r l|)
      (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ _)
  have hproxy := mul_le_mul_of_nonneg_left hmass (B.error.nonnegative z.re)
  have hbackground : |z.im| * A.commonBound ≤ (2 * W * A.commonBound) * Real.exp (-z.re) := by
    calc
      _ ≤ (2 * W / (A.test i).path.rate (previousLevel p hp) z.re) * A.commonBound :=
        mul_le_mul_of_nonneg_right hheight A.commonBound_positive.le
      _ ≤ (2 * W / Real.exp z.re) * A.commonBound :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
          (path_rate_ge_exp_of_common_start (A.test i).geometry (previousLevel p hp) hu))
          A.commonBound_positive.le
      _ = _ := by rw [Real.exp_neg, div_eq_mul_inv]; ring
  dsimp only [dependentTubeError]
  rw [abs_of_nonneg hW]
  dsimp only [precedingSlope, precedingGapSpeed] at *
  nlinarith only [hlinear, hquad, hweighted, hproxy, hbackground]

/-- Any fixed coordinate tolerance is attained throughout all actual
dependent preceding tubes by one common slope cutoff and permitted
threshold. The original left real margin is retained. -/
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
  obtain ⟨tube, hbase, htube⟩ := exists_dependent_preceding_tube_bound B Q base hW
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((dependentTubeError B W).tends_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨far, htubeReady, hfloor⟩ := exists_coupled_threshold_real_floor tube U
  let L : ℝ := 24 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * W ^ 2
  let M : ℝ := max 1 (max (64 * W) (2 * L / ε))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM64 : 64 * W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 2 * L / ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, zero_lt_one.trans_le hM1, hM64,
    fun i u h => hbase i u (htubeReady i u h), ?_⟩
  intro i hp z hdep hz hready hmargin hslope hheight
  have hu := (proxy_mem_starts B hz).2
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

end Hilbert16.Separation

#print axioms Hilbert16.Separation.tube_quadratic_error_le
#print axioms Hilbert16.Separation.coordinate_errors_le_of_norm_linear_remainder
#print axioms Hilbert16.Separation.dependentTubeError
#print axioms Hilbert16.Separation.exists_dependent_preceding_tube_bound
#print axioms Hilbert16.Separation.exists_dependent_preceding_tube_approximation
