import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleLaterCutoffCosts
/-!
When the cutoff reference logarithm exceeds the three-halves power of
the preceding logarithm, its exponential cost pays the full preceding
proxy coordinate. All thresholds and slope cutoffs are common.
Source: §3, lines 998–1007.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)

/-- A three-halves power absorbs any fixed positive linear coefficient
and additive tolerance after a common numerical floor. -/
theorem exists_three_halves_linear_absorption {c : ℝ} (hc : 0 < c) (ε : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T F : ℝ, T₀ ≤ T →
      Real.rpow T ((3 : ℝ) / 2) ≤ F → T + ε ≤ c * F := by
  let T₀ := max 1 (max ε ((2 / c) ^ 2))
  refine ⟨T₀, le_max_left _ _, ?_⟩
  intro T F hT hF
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTε : ε ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hsquare : (2 / c) ^ 2 ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hsqrt : 2 / c ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hsquare
  have hpay : 2 ≤ c * Real.sqrt T := by
    have h := (div_le_iff₀ hc).mp hsqrt
    linarith only [h]
  have hidentity : Real.rpow T ((3 : ℝ) / 2) = Real.sqrt T * T := by
    change T ^ ((3 : ℝ) / 2) = Real.sqrt T * T
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one (ne_of_gt (zero_lt_one.trans_le hT1)), ← Real.sqrt_eq_rpow]
  calc
    T + ε ≤ 2 * T := by linarith only [hTε]
    _ ≤ (c * Real.sqrt T) * T :=
      mul_le_mul_of_nonneg_right hpay (zero_le_one.trans hT1)
    _ = c * Real.rpow T ((3 : ℝ) / 2) := by rw [hidentity]; ring
    _ ≤ c * F := mul_le_mul_of_nonneg_left hF hc.le

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Later-child cutoffs in the large-reference regime pay the preceding
proxy scale divided by its rate, with coefficient one. -/
theorem exists_large_reference_cutoffSource_preceding_proxy_bound
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → p ≤ child → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2) <
            (A.test i).path.referenceLog r z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨c, hc, costFar, Mc, hMc, _, hbase, hcost⟩ :=
    exists_later_cutoffSource_exponential_reference_bound Q base hW
  obtain ⟨T₀, hT₀, habsorb⟩ := exists_three_halves_linear_absorption hc ε
  let reference := enlargeCoupledFarThreshold costFar T₀
  obtain ⟨far, Mg, hMg, hMg64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q reference hW hε hεW
  let M := max Mc Mg
  refine ⟨far, M, hMg.trans_le (le_max_right _ _), hMg64.trans (le_max_right _ _),
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z hz hdep hstart hready hmargin hslope hheight hlarge hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin
    ((le_max_right _ _).trans hslope) hheight
  have hlog : T₀ ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rwa [hexpr] at h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact hT₀.trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hreferenceBound := habsorb _ _ hlog hlarge.le
  have hexp : Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (c * (A.test i).path.referenceLog r z.re) := by
    apply Real.exp_le_exp.mpr
    linarith only [hre, hreferenceBound]
  have hsource := hcost i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hpchild z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference)
    ((le_max_left _ _).trans hslope) hheight hactive
  exact (div_le_self (Real.exp_pos _).le hrateOne).trans (hexp.trans hsource)

end Hilbert16.PackageProofs.WideRectangleUpgrade
