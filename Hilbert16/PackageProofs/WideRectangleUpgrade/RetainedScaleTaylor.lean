import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceRatios.PointBandTaylor
import Hilbert16.PackageProofs.WideRectangleUpgrade.RawRateComparison
/-!
# Common retained-scale Taylor bounds

At positive depth the original request supplies the background Taylor order.
One common threshold therefore gives quadratic bounds on every retained band
and on the actual corrected scales, with each child's own squared rate.
Source: 02-flags.tex:338–407; 03-separation.tex:959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The fixed Taylor constant includes the original background jet bound. -/
def retainedTaylorConstant (A : ControlledPacketTests F b R ι) : ℝ :=
  (8 * (1 + Real.exp 1)) ^ m *
    (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)

theorem retainedTaylorConstant_positive : 0 < retainedTaylorConstant A := by
  have hA := A.commonBound_positive
  unfold retainedTaylorConstant
  positivity

/-- A common threshold gives all band Taylor bounds and a unit rate floor.
Its choice precedes the member, retained level and positive-depth proof. -/
theorem exists_retained_band_quadratic_taylor_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → ∀ l, 1 ≤ (A.test i).path.rate l u) ∧
      ∀ (i : ι) (sign : Bool) (j r : Fin m) (_hp : 0 < p.val) (z : ℂ), j ≤ p → p ≤ r →
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
          retainedTaylorConstant A * z.im ^ 2 * (A.test i).path.scale r z.re *
            (A.test i).path.rate r z.re ^ 2 := by
  obtain ⟨δ, hδ, hcoeff⟩ := Hilbert16.PackageProofs.SourceEnvelope.exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base (T + 1)
  let logFloor := 2 * A.commonBound * (∑ j, Q.epsilon j) + 2
  let speedFloor := 1 + 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|)
  let level := max 1 (max (-Real.log δ) (max logFloor speedFloor))
  let far := enlargeCoupledFarThreshold clock level
  have hrate (i : ι) (u : ℝ) (hready : far.threshold.Ready (A.test i).path u) (l : Fin m) :
      1 ≤ (A.test i).path.rate l u := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), hrate, ?_⟩
  intro i sign j r hp z hj hr hz hready hmargin hheight
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have htime := hfloor i z.re ((A.test i).geometry.path_start.trans_lt hstart).le
    (raiseComparisonThreshold_ready_base hready)
  have htaylor : 1 ≤ R.taylorOrder := (by norm_num : 1 ≤ 2).trans (Q.taylor_order hp)
  refine Hilbert16.PackageProofs.SourceRatios.band_scale_quadratic_point Q htaylor hj hz
    ?_ hmargin hheight hδ hcoeff ?_ ?_ ?_ r hr
  · intro v hv hcv
    exact (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt hcv).le).trans
      (hT v (by linarith only [htime, hv.1])).le
  · intro l
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h
  · intro l
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h
  · intro child l hl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hlevel : -Real.log δ ≤ level := (le_max_left _ _).trans (le_max_right _ _)
    linarith

/-- Actual retained scales inherit the common quadratic estimate through
all collar endpoints, adding only the absolute proxy correction. -/
theorem exists_retained_proxy_quadratic_taylor_threshold (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → ∀ l, 1 ≤ (A.test i).path.rate l u) ∧
      ∀ (i : ι) (r : Fin m) (hp : 0 < p.val) (z : ℂ), p ≤ r → z ∈ B.domain i →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖B.scale i r z - ((A.test i).path.scale r z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
          retainedTaylorConstant A * z.im ^ 2 * (A.test i).path.scale r z.re *
            (A.test i).path.rate r z.re ^ 2 + B.error.value z.re := by
  obtain ⟨far, hbase, hrates, hband⟩ := exists_retained_band_quadratic_taylor_threshold Q base
  refine ⟨far, hbase, hrates, ?_⟩
  intro i r hp z hr hz hready hmargin hheight
  have h := norm_proxy_scale_sub_le_of_band_bounds B hr hz
    (t := ((A.test i).path.scale r z.re : ℂ) + Complex.I * (z.im : ℂ) *
      (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ))
    (fun sign j hj hzj => by
      simpa only [sub_add_eq_sub_sub] using hband i sign j r hp z hj hr hzj hready hmargin hheight)
  simpa only [sub_add_eq_sub_sub] using h

end Hilbert16.PackageProofs.WideRectangleUpgrade
