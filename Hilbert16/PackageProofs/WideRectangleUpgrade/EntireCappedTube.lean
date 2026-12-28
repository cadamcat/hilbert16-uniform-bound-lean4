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
import Hilbert16.PackageProofs.WideRectangleUpgrade.CapTaylorCommon
import Hilbert16.PackageProofs.WideRectangleUpgrade.DependentTubes
import Hilbert16.PackageProofs.WideRectangleUpgrade.EntireCapDefs
import Hilbert16.PackageProofs.WideRectangleUpgrade.EntireCapTubeBound
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
/-!
Preceding tubes for the capped adjacent-free rule with the entire cap
`y (1 - exp (-x / y))`. The tube accuracy is the same as for the parallel
sum `x y / (x + y)`: on the real ray the entire cap is comparable with
`min x y` and its logarithmic derivative is a convex combination of `1` and
the child's rate, and on a tube of width `2 W / Λ_{p-1}` either `|x| ≤ |y| / 2`
(then the cap is `x φ (x / y)` with `φ w = (1 - e^{-w}) / w` close to `1`) or
`x / y` has argument `o(1)` and `|exp (-x / y)| ≤ 1`.
Source: 02-flags.tex:305–320, 426–447, 524–533; 03-separation.tex:326–327,
418–420, 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.BoundedSlopeSuppression
open Hilbert16.PackageProofs.SourceEnvelope (path_start_lt_of_coupledDomain_mem)
open Hilbert16.PackageProofs.SourceRatios (path_rate_ge_exp_of_common_start)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_domain_exponential_width)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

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
theorem exists_entire_capped_preceding_free_tube_approximation (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧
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
  obtain ⟨tube, Mt, _, hbase, htube⟩ :=
    exists_entire_capped_preceding_free_tube_bound B Q base hW
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((cappedFreeTubeError B W).tends_zero.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨far, htubeReady, hfloor⟩ := exists_coupled_threshold_real_floor tube U
  let L : ℝ := 4 * (2048 * Real.exp 2 + 32) * W ^ 2
  let M : ℝ := max Mt (max 1 (2 * L / ε))
  have hMt : Mt ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMpay : 2 * L / ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, zero_lt_one.trans_le hM1, fun i u h => hbase i u (htubeReady i u h), ?_⟩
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
theorem exists_entire_capped_preceding_free_tube_geometry (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 16 * W ≤ M ∧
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
  obtain ⟨central, Mc, _, hMc16, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold B base hW
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, Mp, hMp, hcentralReady, hprevious⟩ :=
    exists_entire_capped_preceding_free_tube_approximation B Q central hW.le hε
  let M : ℝ := max Mc Mp
  refine ⟨far, M, hMp.trans_le (le_max_right _ _), hMc16.trans (le_max_left _ _),
    fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z hstart hready hmargin hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready)
    ((le_max_left _ _).trans hslope) hheight
  obtain ⟨_, hreal, hphase⟩ := hprevious i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z
    hz hready hmargin ((le_max_right _ _).trans hslope) hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

end Hilbert16.PackageProofs.WideRectangleUpgrade
