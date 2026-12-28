import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalTubeTaylorClock
import Hilbert16.Separation.BlockBoundary
import Hilbert16.Separation.BoundaryFreeIdentity
import Hilbert16.Separation.BoundaryFreeTube
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.DependentTube
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.RateTransport
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.RemainderOscillation
import Hilbert16.Separation.SideWidth
import Hilbert16.Separation.TowerTaylor
import Hilbert16.Separation.TowerTaylorStep
import Hilbert16.Separation.UncappedFreeTube
/-! # Clock bounds of tube geometry and rate transport

Source: `03-separation.tex:957–1004,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 14000000 in
/-- The tube control uses rate comparisons and an absolute real floor. -/
theorem exists_proxy_side_width_threshold_clockWithin (B : CoupledProxyFamily G) {v : ℝ} (clock : ClockValuesAtMost B.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign u, (B.narrowing i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u →
        1 / (4 * (A.test i).path.rate p u) ≤
          (((B.narrowing i).geometry.room sign p).side u) := by
  obtain ⟨base, baseClock, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height_clockWithin B.far clock zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let gap := 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ)))
  let level := max 18 (max (Real.exp U) gap)
  let far := enlargeCoupledFarThresholdClockFree base level
  refine ⟨far, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign u hu hready
  have hpath := ((B.narrowing i).geometry.path_start).trans_lt hu
  have hcommon : (A.test i).geometry.commonStart < u :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign
      (real_mem_coupled_domain (B.narrowing i).geometry sign p u hu))
  have hgeometryBound := (hgeometry i u (raiseComparisonThreshold_ready_base hready) hcommon).1
  have hclock : Real.exp U ≤ Real.exp u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    change level ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at h
    rw [(A.test i).path.smallest_log u hpath] at h
    exact ((le_max_left _ _).trans (le_max_right 18 (max (Real.exp U) gap))).trans h
  have hproxyBound := (hU u (Real.exp_le_exp.mp hclock)).le
  have hreference : 18 ≤ (A.test i).path.referenceLog p u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  apply proxy_side_width_of_numerical_bounds B i sign hu hgeometryBound hproxyBound hreference
  intro r hr
  obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
  have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at h
  dsimp only [RateExpression.eval] at h
  have hgapLevel : gap ≤ level := (le_max_right _ _).trans (le_max_right _ _)
  change 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤ _
  dsimp only [gap] at hgapLevel
  linarith

set_option maxHeartbeats 14000000 in
/-- The tube control uses rate comparisons and an absolute real floor. -/
theorem exists_uncapped_preceding_free_tube_approximation_clockWithin (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) {W ε : ℝ} (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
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
  obtain ⟨far, farClock, hbase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base clock U
  refine ⟨far, farClock, hbase, ?_⟩
  intro i hp t next gap ht hnext hgap hrule z hz hready hheight
  have hpath : (A.test i).path.start < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    exact path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have hcontrol := hU z.re (hfloor i z.re hpath.le hready).le
  have hunit : |z.im| ≤ 1 := (proxy_domain_exponential_width B hz).2.trans hcontrol.2.le
  have hnorm := (norm_uncapped_preceding_free_linear_remainder B hp t next ht hnext
    hgap hW hrule hz hunit hheight).trans hcontrol.1.le
  exact ⟨hnorm, coordinate_errors_le_of_norm_linear_remainder hnorm⟩

set_option maxHeartbeats 14000000 in
/-- The tube control uses rate comparisons and an absolute real floor. -/
theorem exists_boundary_preceding_free_tube_approximation_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) {W ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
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
  obtain ⟨taylor, taylorClock, hbase, htaylor⟩ := exists_free_exp_quadratic_taylor_threshold_clockWithin Q base clock
  let logs := enlargeCoupledFarThresholdClockFree taylor N
  have hdecay : Tendsto (fun u : ℝ => (2 * W * A.commonBound) * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * W * A.commonBound)
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
      (hdecay.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))))
  obtain ⟨far, farClock, hlogsReady, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin logs (taylorClock.enlargeClockFree _) U
  refine ⟨far, farClock, fun i u h => hbase i u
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
    have h := enlargeClockFree_level (hlogsReady i z.re hready) he (by rw [hexpr]; trivial)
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

set_option maxHeartbeats 14000000 in
/-- The tube control uses rate comparisons and an absolute real floor. -/
theorem exists_dependent_preceding_tube_bound_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) {W : ℝ} (hW : 0 ≤ W) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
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
  obtain ⟨far, farClock, hbase, htaylor⟩ := exists_proxy_dependent_quadratic_taylor_threshold_clockWithin B Q base clock
  refine ⟨far, farClock, hbase, ?_⟩
  intro i hp z hdep hz hready hmargin hslope hheight
  obtain ⟨hstart, hu⟩ := proxy_mem_starts' B hz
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

set_option maxHeartbeats 14000000 in
/-- The tube control uses rate comparisons and an absolute real floor. -/
theorem exists_coupled_rate_transport_threshold_clockWithin (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i t, far.threshold.Ready (A.test i).path t → base.threshold.Ready (A.test i).path t) ∧
      ∀ i t, (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        ∀ j u v, t ≤ u → t ≤ v →
          (A.test i).path.rate j v ≤ (A.test i).path.rate j u *
            Real.exp (η * |(A.test i).path.referenceLog j v - (A.test i).path.referenceLog j u|) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds hη))
  obtain ⟨far, farClock, hbase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base clock T
  refine ⟨far, farClock, hbase, ?_⟩
  intro i t hpath hready j u v htu htv
  have hroom := far.room_ready i t hpath hready true j
  have hstart : (A.test i).geometry.commonStart < t := by
    simpa only [(A.test i).geometry.common_start] using hroom
  have htail := (hfloor i t ((A.test i).geometry.path_start.trans_lt hpath).le hready).le
  apply path_rate_le_mul_exp_abs_referenceLog_sub (A.test i).geometry j
    (hstart.trans_le htu) (hstart.trans_le htv)
  intro w hw
  have htw : t ≤ w := (le_min htu htv).trans hw.1
  exact (A.geometry_error_bound i w
    ((A.test i).cut_lt_of_commonStart_lt (hstart.trans_le htw)).le).trans (hT w (htail.trans htw)).le

set_option maxHeartbeats 14000000 in
/-- The tube control uses rate comparisons and an absolute real floor. -/
theorem exists_coupled_rectangle_rate_transport_threshold_clockWithin (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    {η : ℝ} (hη : 0 < η) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i t, far.threshold.Ready (A.test i).path t → base.threshold.Ready (A.test i).path t) ∧
      ∀ i t, (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        ∀ j u v X₀ X ε₀ ε, t ≤ u → t ≤ v → X₀ - 1 ≤ X →
          |(A.test i).path.referenceLog j u - X₀| ≤ ε₀ →
          |(A.test i).path.referenceLog j v - X| ≤ ε →
          (A.test i).path.rate j v ≤ (A.test i).path.rate j u *
            Real.exp (η * (X - X₀) + η * (2 + ε₀ + ε)) := by
  obtain ⟨far, farClock, hbase, htransport⟩ := exists_coupled_rate_transport_threshold_clockWithin base clock hη
  refine ⟨far, farClock, hbase, ?_⟩
  intro i t hpath hready j u v X₀ X ε₀ ε htu htv hx h₀ h
  have hroom := far.room_ready i t hpath hready true j
  have hstart : (A.test i).geometry.commonStart < u := by
    rw [(A.test i).geometry.common_start] at hroom
    exact hroom.trans_le htu
  have hrate := (A.test i).geometry.rates_positive true j u
    (by rwa [(A.test i).geometry.common_start])
  have hcoordinate := abs_reference_sub_le_forward_coordinate hx h₀ h
  have hexponent : η * |(A.test i).path.referenceLog j v - (A.test i).path.referenceLog j u| ≤
      η * (X - X₀) + η * (2 + ε₀ + ε) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcoordinate hη.le]
  exact (htransport i t hpath hready j u v htu htv).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hrate.le)

#print axioms exists_proxy_side_width_threshold_clockWithin
#print axioms exists_uncapped_preceding_free_tube_approximation_clockWithin
#print axioms exists_boundary_preceding_free_tube_approximation_clockWithin
#print axioms exists_dependent_preceding_tube_bound_clockWithin
#print axioms exists_coupled_rate_transport_threshold_clockWithin
#print axioms exists_coupled_rectangle_rate_transport_threshold_clockWithin

end Hilbert16.CleanRoom
