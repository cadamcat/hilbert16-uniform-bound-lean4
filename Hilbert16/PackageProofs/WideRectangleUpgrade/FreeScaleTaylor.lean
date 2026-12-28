import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceRatios.PointFreeTaylor
import Hilbert16.PackageProofs.WideRectangleUpgrade.RawRateComparison
/-!
# Common quadratic Taylor bounds at each free rate

A single permitted threshold supplies each original free exponential and its
actual retained proxy with its own squared rate and the same fixed Taylor
constant. The only added proxy term is the absolute correction error.
Source: 03-separation.tex:959–1001.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WideRectangleUpgrade

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.SourceRatios
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common threshold gives the actual original free exponential's
quadratic Taylor bound with its OWN squared rate and one fixed constant. -/
theorem exists_free_exp_quadratic_taylor_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (z : ℂ), (A.test i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
          (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
            (A.test i).path.rate (F.freeNode t) z.re ^ 2 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base (T + 1)
  let level := max 1 (2 * A.commonBound * (∑ j, Q.epsilon j) + 2)
  let far := enlargeCoupledFarThreshold clock level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i t z hstart hready hmargin hheight
  have htime := hfloor i z.re ((A.test i).geometry.path_start.trans_lt hstart).le
    (raiseComparisonThreshold_ready_base hready)
  apply free_exp_quadratic_taylor_point Q t hstart hmargin
  · intro v hv hcv
    exact (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt hcv).le).trans
      (hT v (by linarith only [htime, hv.1])).le
  · obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (F.freeNode t)
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  · obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (F.freeNode t)
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  · exact hheight

/-- The arbitrary actual retained free proxy has the same quadratic
Taylor bound, with only its absolute correction added at the endpoint. -/
theorem exists_proxy_free_scale_quadratic_taylor_threshold (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (z : ℂ), p ≤ F.freeNode t → z ∈ B.domain i →
        (A.test i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖B.scale i (F.freeNode t) z - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
          (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
            (A.test i).path.rate (F.freeNode t) z.re ^ 2 + B.error.value z.re := by
  obtain ⟨far, hbase, htaylor⟩ := exists_free_exp_quadratic_taylor_threshold Q base
  refine ⟨far, hbase, ?_⟩
  intro i t z hindex hz hstart hready hmargin hheight
  have hfree := htaylor i t z hstart hready hmargin hheight
  have hproxy := norm_proxy_free_scale_sub_free_exp B Q t hindex hz
  have heq : B.scale i (F.freeNode t) z - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
      Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ) =
      (B.scale i (F.freeNode t) z - Complex.exp ((A.test i).path.freeLog z t)) +
        (Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hproxy hfree).trans_eq (add_comm _ _))

end Hilbert16.PackageProofs.WideRectangleUpgrade
