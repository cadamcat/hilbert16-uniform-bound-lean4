import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceRatios.RawTaylorInduction
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WideRectangleUpgrade.BlockBoundary
import Hilbert16.PackageProofs.WideRectangleUpgrade.BoundaryFreeIdentity
import Hilbert16.PackageProofs.WideRectangleUpgrade.CapTaylorCommon
import Hilbert16.PackageProofs.WideRectangleUpgrade.DependentTubes
import Hilbert16.PackageProofs.WideRectangleUpgrade.FreeProxyLogs
import Hilbert16.PackageProofs.WideRectangleUpgrade.FreeScaleTaylor
import Hilbert16.PackageProofs.WideRectangleUpgrade.TowerTaylor
import Hilbert16.PackageProofs.WideRectangleUpgrade.TowerTaylorStep
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.UncappedFreeTube
/-!
The boundary-free tower has arbitrary linear-model accuracy on a fixed
preceding-rate tube. Its actual parent derivative pays the tower's final
logarithmic speed. A common terminal-log threshold controls every tower
level, and a common real cutoff pays the exponential gap and proxy error.
Source: §2, lines 324–336 and 449–468; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.BoundedSlopeSuppression
open Hilbert16.PackageProofs.SourceRatios (path_rate_ge_exp_of_common_start)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_domain_exponential_width)

/-- A parent-rate tube pays both the tower's logarithmic displacement
and its quadratic Taylor factor by the inverse square of the real tower. -/
theorem tower_tube_payment {T α R v W : ℝ} (hT : 0 < T) (hα : 0 ≤ α)
    (hR : 0 < R) (hbudget : 2 * T ^ 2 * α ≤ R) (hheight : |v| ≤ 2 * W / R) :
    |v| * α ≤ W / T ^ 2 ∧ v ^ 2 * T ^ 2 * α ^ 2 ≤ W ^ 2 / T ^ 2 := by
  have hwhole := (le_div_iff₀ hR).mp hheight
  have hlocal := mul_le_mul_of_nonneg_left hbudget (abs_nonneg v)
  have hpaid : |v| * α * T ^ 2 ≤ W := by nlinarith only [hwhole, hlocal]
  have hTsq : 0 < T ^ 2 := sq_pos_of_pos hT
  refine ⟨(le_div_iff₀ hTsq).mpr hpaid, ?_⟩
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |v| * α * T ^ 2) hpaid 2
  apply (le_div_iff₀ hTsq).mpr
  calc
    _ = (|v| * α * T ^ 2) ^ 2 := by simp only [mul_pow, sq_abs]; ring
    _ ≤ W ^ 2 := hsq

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One permitted threshold gives any coordinate tolerance on every
actual boundary-free preceding tube, uniformly over bounded tower depth.
The exact original recursion and real Taylor margin remain explicit. -/
theorem exists_boundary_preceding_free_tube_approximation (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t terminal : Fin k) (depth : ℕ) (x₀ : ℝ),
        F.freeNode t = previousLevel p hp → depth ≤ m → 0 < x₀ →
        (∀ w ∈ (A.test i).path.domain, (A.test i).path.freeLog w t =
          ((Complex.exp^[depth]) (Complex.exp ((A.test i).path.freeLog w terminal) ^ 2)) ^ 2 +
            (x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ))) →
        ∀ z : ℂ, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε := by
  let K : ℝ := 2048 * Real.exp 2
  let S : ℝ := 2 * K + 4
  let H : ℝ := S + 4 * (m : ℝ)
  let D : ℝ := 2 * H + 4
  let δ : ℝ := 1 / (4 * (H + 1))
  have hK : 2 ≤ K := by
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [K]
    nlinarith only [h]
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ32 : δ ≤ 1 / 32 := by
    apply one_div_le_one_div_of_le (by norm_num)
    dsimp only [H, S]
    nlinarith only [hK, (show 0 ≤ (m : ℝ) from Nat.cast_nonneg m)]
  have hδK : δ ≤ 1 / (4 * (K + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    dsimp only [H, S]
    nlinarith only [hK, (show 0 ≤ (m : ℝ) from Nat.cast_nonneg m)]
  let N : ℝ := max 1 (max (W / δ) (3 * D * W ^ 2 / ε))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNsmall : W / δ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNcost : 3 * D * W ^ 2 / ε ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨taylor, hbase, htaylor⟩ := exists_free_exp_quadratic_taylor_threshold Q base
  let logs := enlargeCoupledFarThreshold taylor N
  have hdecay : Tendsto (fun u : ℝ => (2 * W * A.commonBound) * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * W * A.commonBound)
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
      (hdecay.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))))
  obtain ⟨far, hlogsReady, hfloor⟩ := exists_coupled_threshold_real_floor logs U
  refine ⟨far, fun i u h => hbase i u
    (raiseComparisonThreshold_ready_base (hlogsReady i u h)), ?_⟩
  intro i hp t terminal depth x₀ ht hdepth hx₀ hrule z hz hready hmargin hheight
  let P := (A.test i).path
  let L := P.rate (F.freeNode terminal) z.re
  let s := P.scale (F.freeNode terminal) z.re
  let x := s ^ 2
  let T := (Real.exp^[depth]) x
  let α := expTowerLogSpeed depth x (2 * L)
  let g := exponentialGap x₀ P.anchor z.re
  let w := Complex.exp (P.freeLog z terminal) ^ 2
  have hstart : (A.test i).geometry.commonStart < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hpath : P.start < z.re := (A.test i).geometry.path_start.trans_lt hstart
  have hL : 0 < L := rate_pos_of_proxy_mem B (F.freeNode terminal) hz
  have hs : 0 < s := Real.exp_pos _
  have hlog : N ≤ P.referenceLog (F.freeNode terminal) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (F.freeNode terminal)
    have h := raiseComparisonThreshold_level (hlogsReady i z.re hready) he
    rw [hexpr] at h
    exact h
  have hs1 : 1 ≤ s := Real.one_le_exp ((zero_le_one.trans hN1).trans hlog)
  have hrefs : P.referenceLog (F.freeNode terminal) z.re ≤ s := by
    have h := Real.add_one_le_exp (P.referenceLog (F.freeNode terminal) z.re)
    change _ ≤ Real.exp (P.referenceLog (F.freeNode terminal) z.re)
    linarith only [h]
  have hsx : s ≤ x := by
    dsimp only [x]
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hx : 1 ≤ x := hs1.trans hsx
  have hxT : x ≤ T := Function.id_le_iterate_of_id_le (f := Real.exp)
    (fun y => by have h := Real.add_one_le_exp y; change y ≤ Real.exp y; linarith only [h]) depth x
  have hT1 : 1 ≤ T := hx.trans hxT
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hTsq : 0 < T ^ 2 := sq_pos_of_pos hT
  have hTquad : T ≤ T ^ 2 := by nlinarith only [mul_nonneg hT.le (sub_nonneg.mpr hT1)]
  have hN : N ≤ T ^ 2 := hlog.trans (hrefs.trans (hsx.trans (hxT.trans hTquad)))
  have hα : 0 ≤ α := expTowerLogSpeed_nonneg hx (by positivity) depth
  have hLα : L ≤ α := by
    have h := expTowerLogSpeed_monotone hx (by positivity : 0 ≤ 2 * L) (Nat.zero_le depth)
    change 2 * L ≤ α at h
    linarith only [h, hL]
  have hmult : expIterateMultiplier depth x * (2 * x * L) = T * α := by
    have h := expTowerLogSpeed_mul_value depth x (2 * L)
    change T * α = expIterateMultiplier depth x * (x * (2 * L)) at h
    nlinarith only [h]
  have hident := boundary_free_reference_and_rate P t terminal depth x₀ hrule hpath
  rw [ht] at hident
  have href : P.referenceLog (previousLevel p hp) z.re = T ^ 2 + g := hident.1
  have hrate : P.rate (previousLevel p hp) z.re = 2 * T ^ 2 * α + g := by
    have hrateRaw := hident.2
    change P.rate (previousLevel p hp) z.re =
      2 * T * (expIterateMultiplier depth x * (2 * x * L)) + g at hrateRaw
    rw [hmult] at hrateRaw
    nlinarith only [hrateRaw]
  have hg : 0 < g := exponentialGap_pos hx₀ P.anchor z.re
  have hprevious := rate_pos_of_proxy_mem B (previousLevel p hp) hz
  have hbudget : 2 * T ^ 2 * α ≤ P.rate (previousLevel p hp) z.re := by
    linarith only [hrate, hg]
  obtain ⟨hangle, hquadratic⟩ := tower_tube_payment hT hα hprevious hbudget hheight
  have hsmall : |z.im| * α ≤ δ := hangle.trans ((div_le_iff₀ hTsq).mpr (by
    have h := (div_le_iff₀ hδ).mp (hNsmall.trans hN)
    nlinarith only [h]))
  have hown : |z.im| * L ≤ 1 / 32 :=
    ((mul_le_mul_of_nonneg_left hLα (abs_nonneg z.im)).trans hsmall).trans hδ32
  have hseedSmall : |z.im| * L ≤ 1 / (4 * (K + 1)) :=
    ((mul_le_mul_of_nonneg_left hLα (abs_nonneg z.im)).trans hsmall).trans hδK
  have hownTube : |z.im| ≤ 1 / (32 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 32 * L)).mpr
    nlinarith only [hown]
  have hLlower : Real.exp z.re ≤ L :=
    path_rate_ge_exp_of_common_start (A.test i).geometry (F.freeNode terminal) hstart
  have hradius : 1 / (32 * L) ≤ Real.exp (-z.re) / 32 := by
    calc
      _ = (1 / L) / 32 := by field_simp
      _ ≤ (1 / Real.exp z.re) / 32 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hLlower) (by norm_num)
      _ = _ := by rw [one_div, Real.exp_neg]
  have hownMargin := (add_le_add le_rfl hradius).trans_lt hmargin
  have hraw := htaylor i terminal z hstart
    (raiseComparisonThreshold_ready_base (hlogsReady i z.re hready)) hownMargin hownTube
  have hsquare := norm_scaled_sq_linear_remainder_le hs hL.le (by positivity : 0 ≤ K) hseedSmall hraw
  have hseed : ‖w - (x : ℂ) - Complex.I * (z.im : ℂ) * ((x * (2 * L) : ℝ) : ℂ)‖ ≤
      S * z.im ^ 2 * x * (2 * L) ^ 2 := by
    have heq : x * (2 * L) = 2 * s ^ 2 * L := by dsimp only [x]; ring
    rw [heq]
    have hnonneg : 0 ≤ S * z.im ^ 2 * x * L ^ 2 := by positivity
    change ‖w - (x : ℂ) - Complex.I * (z.im : ℂ) * ((2 * s ^ 2 * L : ℝ) : ℂ)‖ ≤
      S * z.im ^ 2 * x * L ^ 2 at hsquare
    nlinarith only [hsquare, hnonneg]
  have hdepthReal : (depth : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdepth
  have hdepthSmall : |z.im| * α ≤ 1 / (4 * (S + 4 * (depth : ℝ) + 1)) := by
    apply hsmall.trans
    apply one_div_le_one_div_of_le (by positivity)
    dsimp only [H]
    nlinarith only [hdepthReal]
  have htower := norm_sq_exp_iterate_linear_remainder_le hx (by positivity : 0 ≤ 2 * L)
    hS depth hdepthSmall hseed
  change ‖((Complex.exp^[depth]) w) ^ 2 - ((T ^ 2 : ℝ) : ℂ) -
    Complex.I * (z.im : ℂ) * ((2 * T ^ 2 * α : ℝ) : ℂ)‖ ≤
    (2 * (S + 4 * (depth : ℝ)) + 4) * z.im ^ 2 * T ^ 2 * α ^ 2 at htower
  have hcoeff : 2 * (S + 4 * (depth : ℝ)) + 4 ≤ D := by
    dsimp only [D, H]
    nlinarith only [hdepthReal]
  have hcost : D * W ^ 2 / T ^ 2 ≤ ε / 3 := by
    apply (div_le_iff₀ hTsq).mpr
    have h := (div_le_iff₀ hε).mp (hNcost.trans hN)
    nlinarith only [h]
  have htowerBound : ‖((Complex.exp^[depth]) w) ^ 2 - ((T ^ 2 : ℝ) : ℂ) -
      Complex.I * (z.im : ℂ) * ((2 * T ^ 2 * α : ℝ) : ℂ)‖ ≤ ε / 3 := by
    calc
      _ ≤ (2 * (S + 4 * (depth : ℝ)) + 4) * z.im ^ 2 * T ^ 2 * α ^ 2 := htower
      _ ≤ D * z.im ^ 2 * T ^ 2 * α ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hcoeff
          (show 0 ≤ z.im ^ 2 * T ^ 2 * α ^ 2 by positivity)]
      _ ≤ D * W ^ 2 / T ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hquadratic hD
        calc
          _ = D * (z.im ^ 2 * T ^ 2 * α ^ 2) := by ring
          _ ≤ D * (W ^ 2 / T ^ 2) := h
          _ = _ := by ring
      _ ≤ ε / 3 := hcost
  have hLone : 1 ≤ L := (Real.one_le_exp (proxy_domain_exponential_width B hz).1.le).trans hLlower
  have hunit : |z.im| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hLone (abs_nonneg z.im)
    nlinarith only [h, hown]
  have hgap := norm_uncapped_gap_linear_remainder hx₀.le hunit (z := z) (anchor := P.anchor)
  change ‖(x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)) - (g : ℂ) -
    Complex.I * (z.im : ℂ) * (g : ℂ)‖ ≤ g * z.im ^ 2 at hgap
  have hwhole := (le_div_iff₀ hprevious).mp hheight
  have hwholeSquared := mul_le_mul_of_nonneg_right hwhole (abs_nonneg z.im)
  have hgapBudget := mul_le_mul_of_nonneg_right
    (show g ≤ P.rate (previousLevel p hp) z.re by nlinarith only [hrate, hbudget, hα, hT.le])
    (sq_nonneg z.im)
  have hwidth := mul_le_mul_of_nonneg_left (proxy_domain_exponential_width B hz).2
    (show 0 ≤ 2 * W by positivity)
  have hgapDecay : g * z.im ^ 2 ≤ (2 * W * A.commonBound) * Real.exp (-z.re) := by
    calc
      _ ≤ P.rate (previousLevel p hp) z.re * z.im ^ 2 := hgapBudget
      _ = (|z.im| * P.rate (previousLevel p hp) z.re) * |z.im| := by
        rw [← sq_abs z.im]
        ring
      _ ≤ 2 * W * |z.im| := hwholeSquared
      _ ≤ 2 * W * (A.commonBound * Real.exp (-z.re)) := hwidth
      _ = _ := by ring
  have hcontrol := hU z.re (hfloor i z.re hpath.le hready).le
  have hproxy := norm_proxy_free_logarithm_sub_freePath B t (Or.inr (by
    rw [ht]; dsimp only [previousLevel]; omega)) hz
  rw [ht] at hproxy
  have hrecursive := hrule z (proxy_domain_subset_path B i hz)
  let q0 := B.logarithm i (previousLevel p hp) z - P.freeLog z t
  let q1 := ((Complex.exp^[depth]) w) ^ 2 - ((T ^ 2 : ℝ) : ℂ) -
    Complex.I * (z.im : ℂ) * ((2 * T ^ 2 * α : ℝ) : ℂ)
  let q2 := (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)) - (g : ℂ) -
    Complex.I * (z.im : ℂ) * (g : ℂ)
  have heq : B.logarithm i (previousLevel p hp) z - (P.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ) = q0 + q1 + q2 := by
    dsimp only [q0, q1, q2, w]
    rw [hrecursive, href, hrate]
    push_cast
    ring
  have hnorm : ‖B.logarithm i (previousLevel p hp) z -
      (P.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ε := by
    rw [heq]
    have htriangle := (norm_add_le (q0 + q1) q2).trans (add_le_add (norm_add_le q0 q1) le_rfl)
    change ‖q0‖ ≤ B.error.value z.re at hproxy
    change ‖q1‖ ≤ ε / 3 at htowerBound
    change ‖q2‖ ≤ g * z.im ^ 2 at hgap
    linarith only [htriangle, hproxy, htowerBound, hgap, hgapDecay, hcontrol.1, hcontrol.2]
  exact ⟨hnorm, coordinate_errors_le_of_norm_linear_remainder hnorm⟩

end Hilbert16.PackageProofs.WideRectangleUpgrade
