import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.WeightedDefects
/-!
The source-height supremum in the weighted maximum estimate is finite
at every fixed left column. Escape controls a forward tail, while a
compact real interval controls the remaining heights. The actual weighted
defect then retains the spare half-cost and its scale damping, as in §3,
lines 833–853.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Active sources have positive original costs on the proxy domain,
using that domain's actual packet readiness. -/
theorem proxy_source_cost_positive (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    0 < ((G.packet i sign).source q).cost z := by
  exact ((G.packet i sign).source q).cost_positive z
    ((G.packet i sign).source_in_band q hactive)
    (B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩)) hactive

/-- Every fixed positive weight and precision has a finite source-height
supremum without changing the chosen left column. -/
theorem bddAbove_weightedSourceHeights (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (left H c : ℝ)
    (hH : 0 < H) (hc : 0 < c) :
    BddAbove (weightedSourceHeights B i left H c) := by
  obtain ⟨far, _, hescape⟩ := ratios.escape (2 * H / c) (by positivity)
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  let T := max T₀ ((A.test i).geometry.commonStart + 1)
  have hcontinuous : Continuous ((A.test i).path.scale p) :=
    Real.continuous_exp.comp ((A.test i).path.referenceLog_smooth p).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc left T)).bddAbove_image
    hcontinuous.continuousOn
  refine ⟨max 0 (H * B.comparison * M), ?_⟩
  rintro v (hv | hv)
  · have hv0 : v = 0 := mem_singleton_iff.mp hv
    subst v
    exact le_max_left _ _
  · obtain ⟨sign, q, z, hz, hleft, hactive, rfl⟩ := hv
    by_cases hlate : T ≤ z.re
    · have hcost := (hescape i sign q z hz (fun _ => (le_max_right _ _).trans hlate)
        (hT z.re ((le_max_left _ _).trans hlate)) hactive).1
      have hpaid := mul_le_mul_of_nonneg_left hcost (show 0 ≤ c / 2 by positivity)
      have hcancel : c / 2 * (2 * H / c) = H := by field_simp
      rw [← mul_assoc, hcancel] at hpaid
      exact (sub_nonpos.mpr hpaid).trans (le_max_left _ _)
    · have hdom : z ∈ B.domain i := ⟨sign, hz⟩
      have hscale : (A.test i).path.scale p z.re ≤ M :=
        hM (mem_image_of_mem _ ⟨hleft.le, (lt_of_not_ge hlate).le⟩)
      have hbarrier : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
        B.barrier_bound i z (subset_closure hdom)
      have hcost := proxy_source_cost_positive B hz hactive
      calc
        H * B.x i z - c / 2 * ((G.packet i sign).source q).cost z ≤ H * B.x i z :=
          sub_le_self _ (mul_nonneg (by positivity) hcost.le)
        _ ≤ H * (B.comparison * (A.test i).path.scale p z.re) :=
          mul_le_mul_of_nonneg_left hbarrier hH.le
        _ ≤ H * (B.comparison * M) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hscale B.comparison_positive.le) hH.le
        _ = H * B.comparison * M := by ring
        _ ≤ max 0 (H * B.comparison * M) := le_max_right _ _

/-- The inserted zero makes the actual finite source-height supremum
nonnegative. -/
theorem weightedSourceHeights_sSup_nonneg (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (left H c : ℝ)
    (hH : 0 < H) (hc : 0 < c) :
    0 ≤ sSup (weightedSourceHeights B i left H c) := by
  apply le_csSup (bddAbove_weightedSourceHeights B ratios i left H c hH hc)
  exact Or.inl (mem_singleton 0)

/-- Each actual active source height lies below that finite supremum. -/
theorem active_weightedSourceHeight_le_sSup (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} {sign : Bool}
    {q : Fin (G.packet i sign).sourceCount} {z : ℂ} (left H c : ℝ)
    (hH : 0 < H) (hc : 0 < c)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    H * B.x i z - c / 2 * ((G.packet i sign).source q).cost z ≤
      sSup (weightedSourceHeights B i left H c) := by
  apply le_csSup (bddAbove_weightedSourceHeights B ratios i left H c hH hc)
  exact Or.inr ⟨sign, q, z, hz, hleft, hactive, rfl⟩

/-- The original source estimate retains any smaller positive precision
with the original family's common prefactor. -/
theorem norm_proxy_source_le_precision (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ} {c : ℝ}
    (hc : c ≤ G.sourcePrecision)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    ‖((G.packet i sign).source q).value z‖ ≤
      G.commonBound * Real.exp (-c * ((G.packet i sign).source q).cost z) := by
  have hcost := proxy_source_cost_positive B hz hactive
  have hprecision := hc.trans (G.source_precision i sign q)
  have hexp := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hprecision) hcost.le)
  exact (((G.packet i sign).source q).estimate z
    ((G.packet i sign).source_in_band q hactive)
    (B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩))).trans
      (mul_le_mul (G.source_prefactor i sign q) hexp (Real.exp_pos _).le
        G.commonBound_positive.le)

/-- The finite height pays for exactly half the cost of a gauged source.
The scale damping is retained explicitly. -/
theorem norm_gauged_proxy_source_le_weighted_height (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} {sign : Bool}
    {q : Fin (G.packet i sign).sourceCount} {z : ℂ} (left H D c : ℝ)
    (hH : 0 < H) (hc : 0 < c) (hcG : c ≤ G.sourcePrecision)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    ‖coupledGauge B i H D z * ((G.packet i sign).source q).value z‖ ≤
      G.commonBound *
        (Real.exp (sSup (weightedSourceHeights B i left H c)) *
          Real.exp (-(c / 2) * ((G.packet i sign).source q).cost z) *
            Real.exp (-D * (B.scale i p z).re)) := by
  have hsource := norm_proxy_source_le_precision B hcG hz hactive
  have hheight := active_weightedSourceHeight_le_sSup B ratios left H c hH hc hz hleft hactive
  rw [norm_mul, norm_coupledGauge]
  calc
    _ ≤ Real.exp (H * B.x i z - D * (B.scale i p z).re) *
        (G.commonBound * Real.exp (-c * ((G.packet i sign).source q).cost z)) :=
      mul_le_mul_of_nonneg_left hsource (Real.exp_pos _).le
    _ = G.commonBound * Real.exp
        ((H * B.x i z - D * (B.scale i p z).re) -
          c * ((G.packet i sign).source q).cost z) := by
      simp only [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
    _ = G.commonBound *
        (Real.exp (H * B.x i z - c / 2 * ((G.packet i sign).source q).cost z) *
          Real.exp (-(c / 2) * ((G.packet i sign).source q).cost z) *
            Real.exp (-D * (B.scale i p z).re)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hheight) (Real.exp_pos _).le)
        (Real.exp_pos _).le) G.commonBound_positive.le

/-- The actual weighted defect has the spare-cost exponential bound at
every source-ready point right of a left column in the forward window. Its
common prefactor precedes H, and no change to the fixed left column is made. -/
theorem norm_coupledWeightedSource_le_spare_cost (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} {sign : Bool} {z : ℂ}
    (left H D : ℝ) (hH : 0 < H)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re)
    (hwleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hbarrier : DifferentiableAt ℂ (B.barrier i) z)
    (hready : S.far.threshold.Ready (A.test i).path z.re) :
    ‖coupledWeightedSource B i left H D z‖ ≤
      ((G.sourceCount : ℝ) * G.commonBound * S.amplitude) *
        Real.exp (sSup (weightedSourceHeights B i left H G.sourcePrecision)) *
          Real.exp (-D * (B.scale i p z).re) * Real.exp (-z.re) := by
  let s := sSup (weightedSourceHeights B i left H G.sourcePrecision)
  let termBound := G.commonBound * S.amplitude *
    (Real.exp s * Real.exp (-D * (B.scale i p z).re) * Real.exp (-z.re))
  have hterm (q : Fin (G.packet i sign).sourceCount) :
      ‖coupledGauge B i H D z * ((G.packet i sign).source q).value z‖ ≤ termBound := by
    by_cases hzero : ((G.packet i sign).source q).value z = 0
    · rw [hzero, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg G.commonBound_positive.le S.amplitude_positive.le)
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
    · have hspare := S.spare_cost i sign q z ((B.narrowing i).coupled_subset sign hz) hready hzero
      have h := norm_gauged_proxy_source_le_weighted_height B ratios left H D
        G.sourcePrecision hH G.sourcePrecision_positive le_rfl hz hleft hzero
      calc
        _ ≤ G.commonBound * (Real.exp s *
            Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) *
              Real.exp (-D * (B.scale i p z).re)) := h
        _ ≤ G.commonBound * (Real.exp s * (S.amplitude * Real.exp (-z.re)) *
              Real.exp (-D * (B.scale i p z).re)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hspare (Real.exp_pos _).le) (Real.exp_pos _).le)
              G.commonBound_positive.le
        _ = termBound := by dsimp only [termBound]; ring
  have hdom : z ∈ B.domain i := ⟨sign, hz⟩
  have hcut : z ∈ B.domain i ∩ {w : ℂ | left < w.re} := ⟨hdom, hleft⟩
  rw [coupledWeightedSource, indicator_of_mem hcut]
  change ‖pathDefect (coupledWeightedValue B i H D) z‖ ≤ _
  rw [pathDefect_coupledWeightedValue_at B H D hdom (hwleft.trans_lt hleft) hbarrier,
    pathDefect_proxyValue Q B hdom,
    show pathDefect (fullCoupledValue G i) z =
      ∑ q, ((G.packet i sign).source q).value z from
        fullCoupledValue_exact_defect Q ((B.narrowing i).coupled_subset sign hz)
          ⟨hwleft.trans hleft.le, B.far.packet_ready i z.re (B.ready i z hdom)⟩, Finset.mul_sum]
  calc
    _ ≤ ∑ q, ‖coupledGauge B i H D z * ((G.packet i sign).source q).value z‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount, termBound := Finset.sum_le_sum fun q _ => hterm q
    _ = ((G.packet i sign).sourceCount : ℝ) * termBound := by simp
    _ ≤ (G.sourceCount : ℝ) * termBound := mul_le_mul_of_nonneg_right
      (by exact_mod_cast G.source_count i sign)
      (mul_nonneg (mul_nonneg G.commonBound_positive.le S.amplitude_positive.le)
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le))
    _ = _ := by dsimp only [termBound, s]; ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_source_cost_positive
#print axioms Hilbert16.Separation.bddAbove_weightedSourceHeights
#print axioms Hilbert16.Separation.weightedSourceHeights_sSup_nonneg
#print axioms Hilbert16.Separation.active_weightedSourceHeight_le_sSup
#print axioms Hilbert16.Separation.norm_gauged_proxy_source_le_weighted_height
#print axioms Hilbert16.Separation.norm_coupledWeightedSource_le_spare_cost
