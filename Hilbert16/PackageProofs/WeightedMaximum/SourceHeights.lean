import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
/-!
# Weighted source heights on a fixed cut

For each member and each fixed weight, source escape bounds the forward
part of the source heights. The original reference scale controls the
remaining compact real interval. The finite height then pays for half
the cost of each actual source while retaining the other half as decay.
Source: 03-separation.tex:833–853,1396–1407.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual source heights, with zero inserted to ensure nonnegativity.
Source: 03-separation.tex:833–853. -/
def sourceHeightSet (B : CoupledProxyFamily G) (i : ι) (left H c : ℝ) : Set ℝ :=
  {0} ∪ {v | ∃ (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
    z ∈ coupledDomain (B.narrowing i).geometry sign p ∧ left < z.re ∧
    ((G.packet i sign).source q).value z ≠ 0 ∧
    v = H * B.x i z - c / 2 * ((G.packet i sign).source q).cost z}

/-- The exponential source gauge retains both real exponents.
Source: 03-separation.tex:823–853. -/
theorem norm_source_gauge (B : CoupledProxyFamily G) (i : ι) (H D : ℝ) (z : ℂ) :
    ‖Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z)‖ =
      Real.exp (H * B.x i z - D * (B.scale i p z).re) := by
  simp [Complex.norm_exp, CoupledProxyFamily.x]

/-- Every permitted finite threshold is eventually ready on each member. -/
theorem eventually_ready_coupledFarThreshold (far : CoupledFarThreshold G) (i : ι) :
    ∀ᶠ u in atTop, far.threshold.Ready (A.test i).path u := by
  change ∀ᶠ u in atTop, ∀ e ∈ far.threshold.comparisons, e.2 ≤ e.1.eval (A.test i).path u
  apply (eventually_all_finite (List.finite_toSet far.threshold.comparisons)).mpr
  intro e he
  obtain ⟨t, ht, hexpr⟩ := far.expressions e he
  have hb := (A.comparisons_diverge i t ht).eventually (eventually_ge_atTop e.2)
  rw [← hexpr] at hb
  exact hb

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
theorem sourceHeightSet_bddAbove (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (left H c : ℝ)
    (hH : 0 < H) (hc : 0 < c) :
    BddAbove (sourceHeightSet B i left H c) := by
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
theorem sourceHeightSet_sSup_nonneg (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (left H c : ℝ)
    (hH : 0 < H) (hc : 0 < c) :
    0 ≤ sSup (sourceHeightSet B i left H c) := by
  apply le_csSup (sourceHeightSet_bddAbove B ratios i left H c hH hc)
  exact Or.inl (mem_singleton 0)

/-- Each actual active source height lies below that finite supremum. -/
theorem active_source_height_le_sSup (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} {sign : Bool}
    {q : Fin (G.packet i sign).sourceCount} {z : ℂ} (left H c : ℝ)
    (hH : 0 < H) (hc : 0 < c)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    H * B.x i z - c / 2 * ((G.packet i sign).source q).cost z ≤
      sSup (sourceHeightSet B i left H c) := by
  apply le_csSup (sourceHeightSet_bddAbove B ratios i left H c hH hc)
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
theorem norm_gauged_source_le_source_height (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} {sign : Bool}
    {q : Fin (G.packet i sign).sourceCount} {z : ℂ} (left H D c : ℝ)
    (hH : 0 < H) (hc : 0 < c) (hcG : c ≤ G.sourcePrecision)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p) (hleft : left < z.re)
    (hactive : ((G.packet i sign).source q).value z ≠ 0) :
    ‖Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z) * ((G.packet i sign).source q).value z‖ ≤
      G.commonBound *
        (Real.exp (sSup (sourceHeightSet B i left H c)) *
          Real.exp (-(c / 2) * ((G.packet i sign).source q).cost z) *
            Real.exp (-D * (B.scale i p z).re)) := by
  have hsource := norm_proxy_source_le_precision B hcG hz hactive
  have hheight := active_source_height_le_sSup B ratios left H c hH hc hz hleft hactive
  rw [norm_mul, norm_source_gauge]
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

end Hilbert16.PackageProofs.WeightedMaximum
