import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.RateTransport
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleEarlyCutoffCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleJoinCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleLargeReferenceCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectanglePayment
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleSmallReferenceCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
One common lower cost bound for every actual source on a dependent
preceding rectangle. The first positive child selects the cutoff estimate;
join and cutoff costs share a positive coefficient chosen before any
member, source or point. A small rectangle weight then pays half the cost.
Source: §3, lines 983–1053.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every active actual source on the dependent preceding tube has the
same positive coordinate-over-rate cost bound. No source mechanism or
leading child is supplied as an input. -/
theorem exists_source_preceding_proxy_cost_bound
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ d : ℝ, 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
          (A.test i).path.rate (previousLevel p hp) z.re) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨dj, hdj, joinFar, Mj, hMj, hMj64, hbase, hjoin⟩ :=
    exists_joinSource_preceding_proxy_bound Q B base hW hε hεW
  obtain ⟨earlyFar, Me, _, _, hjoinReady, hearly⟩ :=
    exists_early_cutoffSource_preceding_proxy_bound Q B joinFar hW hε hεW
  obtain ⟨largeFar, Ml, _, _, hearlyReady, hlarge⟩ :=
    exists_large_reference_cutoffSource_preceding_proxy_bound Q B earlyFar hW hε hεW
  obtain ⟨ds, hds, far, Ms, _, _, hlargeReady, hsmall⟩ :=
    exists_small_reference_cutoffSource_preceding_proxy_bound Q B largeFar hW hε hεW
  let d := min dj (min 1 ds)
  let M := max Mj (max Me (max Ml Ms))
  have hd : 0 < d := lt_min hdj (lt_min zero_lt_one hds)
  have hdj' : d ≤ dj := min_le_left _ _
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hds' : d ≤ ds := (min_le_right _ _).trans (min_le_right _ _)
  have hMjM : Mj ≤ M := le_max_left _ _
  have hMeM : Me ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMlM : Ml ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMsM : Ms ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨d, hd, far, M, hMj.trans_le hMjM, hMj64.trans hMjM,
    fun i u h => hbase i u (hjoinReady i u (hearlyReady i u (hlargeReady i u h))), ?_⟩
  intro i sign hp q z hz hdep hstart hready hmargin hslope hheight hactive
  have hreadyLarge := hlargeReady i z.re hready
  have hreadyEarly := hearlyReady i z.re hreadyLarge
  have hreadyJoin := hjoinReady i z.re hreadyEarly
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have hnonneg : 0 ≤ Real.exp (B.logarithm i (previousLevel p hp) z).re /
      (A.test i).path.rate (previousLevel p hp) z.re :=
    div_nonneg (Real.exp_pos _).le hrate.le
  cases hmechanism : ((G.packet i sign).source q).mechanism with
  | join j hj =>
    exact (mul_le_mul_of_nonneg_right hdj' hnonneg).trans
      (hjoin i sign hp q j hj hmechanism z hdep hstart hreadyJoin hmargin
        (hMjM.trans hslope) hheight hactive)
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
    by_cases hchildp : child < p
    · have hcost := hearly i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
        child hpositive hchildbefore hchildp z hz hdep hstart hreadyEarly hmargin
        (hMeM.trans hslope) hheight hactive
      exact (mul_le_mul_of_nonneg_right hd1 hnonneg).trans (by simpa using hcost)
    · have hpchild : p ≤ child := le_of_not_gt hchildp
      by_cases hsmallReference : (A.test i).path.referenceLog r z.re ≤
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2)
      · have hcost := hsmall i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
          child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin
          (hMsM.trans hslope) hheight hsmallReference hactive
        exact (mul_le_mul_of_nonneg_right hds' hnonneg).trans (by
          simpa only [mul_div_assoc] using hcost)
      · have hcost := hlarge i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
          child hpositive hchildbefore hpchild z hz hdep hstart hreadyLarge hmargin
          (hMlM.trans hslope) hheight (lt_of_not_ge hsmallReference) hactive
        exact (mul_le_mul_of_nonneg_right hd1 hnonneg).trans (by simpa using hcost)

/-- One positive amplitude pays half of every actual source cost on the
dependent preceding rectangle, using rate transport from a common earlier
cut. Every gauged source retains its negative half-cost and the original
common prefactor. The cut, anchor, curvature and source are chosen later. -/
theorem exists_preceding_rectangle_paid_sources
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ a : ℝ, 0 < a ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (t u₀ κ : ℝ) (z : ℂ),
        (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
        let weight := stripWeight κ (X₀ - 1)
          (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)
        X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
        (((G.packet i sign).source q).value z ≠ 0 →
          weight.re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤
          G.commonBound * Real.exp (-(G.sourcePrecision / 2) *
            ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤ G.commonBound := by
  obtain ⟨d, hd, costFar, Mc, hMc, hMc64, hbase, hcost⟩ :=
    exists_source_preceding_proxy_cost_bound Q B base hW hε hεW
  obtain ⟨geometryFar, Mg, _, _, hcostReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q costFar hW hε hεW
  obtain ⟨far, hgeometryReady, htransport⟩ :=
    exists_coupled_rectangle_rate_transport_threshold geometryFar (η := (1 : ℝ) / 4) (by norm_num)
  obtain ⟨a, ha, hpay⟩ := exists_stripWeight_amplitude_for_half_cost
    G.sourcePrecision_positive hd ((1 : ℝ) / 4 * (2 + 0 + ε))
  let M := max Mc Mg
  refine ⟨a, ha, far, M, hMc.trans_le (le_max_left _ _), hMc64.trans (le_max_left _ _),
    fun i u h => hbase i u (hcostReady i u (hgeometryReady i u h)), ?_⟩
  intro i sign hp q t u₀ κ z ht hreadyt htu₀ htz hκ hκsmall hz hdep hstart hready
    hmargin hslope hheight
  dsimp only
  intro hx
  have hreadyGeometry := hgeometryReady i z.re hready
  have hcoordinates := hgeometry i hp z hdep hstart hreadyGeometry hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have hrate₀ : 0 < (A.test i).path.rate (previousLevel p hp) u₀ :=
    (A.test i).geometry.rates_positive true (previousLevel p hp) u₀
      ((far.room_ready i t ht hreadyt true (previousLevel p hp)).trans_le htu₀)
  have hcoordinateError : |(A.test i).path.referenceLog (previousLevel p hp) z.re -
      (B.logarithm i (previousLevel p hp) z).re| ≤ ε := by
    rw [abs_sub_comm]
    exact hcoordinates.2.1
  have hrateTransport := htransport i t ht hreadyt (previousLevel p hp) u₀ z.re
    ((A.test i).path.referenceLog (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) z).re 0 ε htu₀ htz hx
    (by simp) hcoordinateError
  let weight : ℂ → ℂ := fun w => stripWeight κ
    ((A.test i).path.referenceLog (previousLevel p hp) u₀ - 1)
    (a * Real.exp ((A.test i).path.referenceLog (previousLevel p hp) u₀) /
      (A.test i).path.rate (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) w)
  have hpayment : ((G.packet i sign).source q).value z ≠ 0 →
      (weight z).re ≤ G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z := by
    intro hactive
    exact hpay κ ((1 : ℝ) / 4) _ _ _ _ (B.logarithm i (previousLevel p hp) z)
      hκ (by norm_num) (by linarith only [hκsmall]) hrate₀ hrate hx hrateTransport
      (hcost i sign hp q z hz hdep hstart (hcostReady i z.re hreadyGeometry) hmargin
        ((le_max_left _ _).trans hslope) hheight hactive)
  exact ⟨hpayment, norm_exp_weight_mul_proxy_source_le_half_cost B (q := q) (weight := weight) hz hpayment,
    norm_exp_weight_mul_proxy_source_le_commonBound B (q := q) (weight := weight) hz hpayment⟩

end Hilbert16.PackageProofs.WideRectangleUpgrade
