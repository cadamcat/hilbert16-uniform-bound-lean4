import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.PaidFringeTransfer
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleComponent
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleEdges
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleFrontier
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
The dependent preceding-fringe transfer with only real end columns left
to estimate. All sources and coordinate edges are paid using common
parameters, and named comparisons supply the necessary anchor floors.
The target exponent is a positive multiple of the preceding join cost.
Source: §3, lines 959–1058.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)
open Hilbert16.PackageProofs.HolomorphicProxies
  (enlargeCoupledFarThreshold raiseComparisonThreshold_ready_base raiseComparisonThreshold_level)
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_source_cost_positive)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Fixed rectangle parameters transfer any paid real end columns to
the raw preceding fringe. Source and coordinate-edge payment, anchor
floors and the positive join-cost exponent are included in the result. -/
theorem exists_dependent_precedingFringe_real_column_transfer
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (precision slopeThreshold : ℝ) (hprecision : 0 < precision)
    (centralFar : CoupledFarThreshold G)
    (centralBound : ∀ i (hp : 0 < p.val) z, z ∈ centralCoupledTargets B i →
      (A.test i).workingAnchor ≤ z.re → centralFar.threshold.Ready (A.test i).path z.re →
      slopeThreshold ≤ precedingSlope (A.test i).path p hp z.re →
      ‖B.value i z‖ ≤ Real.exp
        (-Real.exp (precision * (A.test i).path.referenceLog (previousLevel p hp) z.re))) (base : CoupledFarThreshold G) :
    ∃ W κ θ B₁ K a c : ℝ,
      A.commonBound + 1 < W ∧ 0 < κ ∧ κ ≤ 3 / 4 ∧ κ * W = Real.pi / 2 ∧
      0 ≤ θ ∧ θ < Real.pi / 2 ∧ 2 ≤ B₁ ∧ 0 < K ∧ 0 < a ∧ 0 < c ∧
      c = a * Real.sinh (κ / 2) * Real.cos θ ∧
      ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right →
        (A.test i).workingAnchor ≤ left →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ factor boundary : ℝ, 0 ≤ factor → factor ≤ 1 → 1 ≤ boundary →
          (∀ w ∈ closure U, (w.re = left ∨ w.re = right) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K) * Real.exp
              (-(factor * c * (A.test i).path.joinCost (previousLevel p hp) z.re)) := by
  obtain ⟨W, κ, θ, B₁, hW, hκ, hκsmall, _, hκW, hθdef, hθnonneg, hθ, hB₁, hgap⟩ :=
    exists_rectangle_weight_parameters A.commonBound_positive hprecision
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [A.commonBound_positive]
  obtain ⟨K, a, hK, ha, transfer, Mt, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_paid_rectangle_transfer Q B base hW
  obtain ⟨edges, Me, T, _, _, hT, htransferReady, hedge⟩ :=
    exists_proxy_coordinate_edge_weighted_bound Q B precision slopeThreshold hprecision centralFar centralBound transfer hhalfW hκ.le ha.le
      (by linarith only [hB₁]) hκW hgap
  let far := enlargeCoupledFarThreshold edges T
  let M := max Mt Me
  let c := a * Real.sinh (κ / 2) * Real.cos θ
  have hc : 0 < c := mul_pos (mul_pos ha (Real.sinh_pos_iff.mpr
    (div_pos hκ (by norm_num))))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩)
  refine ⟨W, κ, θ, B₁, K, a, c, hW, hκ, hκsmall, hκW, hθnonneg, hθ, hB₁,
    hK, ha, hc, rfl, far, M, hMt.trans_le (le_max_left _ _),
    hMt64.trans (le_max_left _ _),
    fun i u h => hbase i u (htransferReady i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign hp z left right hz hdep hcolumn hanchor hguards
  dsimp only
  intro factor boundary hfactor hfactorOne hboundary hcolumns
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hlr : left < right := hcolumn.1.trans hcolumn.2
  have htarget := hguards z.re ⟨hcolumn.1.le, hcolumn.2.le⟩
  have hX₀ : T ≤ X₀ := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level htarget.2.1 he
    rwa [hexpr] at h
  have hrate₀ : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level htarget.2.1 he
    rw [hexpr] at h
    exact hT.trans h
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u (raiseComparisonThreshold_ready_base hr), hm,
      (le_max_left _ _).trans hσ⟩
  have hfrontier : ∀ w ∈ closure U,
      (w.re = left ∨ w.re = right ∨
        (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
        (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
        |(B.logarithm i (previousLevel p hp) w).im| = W) →
      ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re ≤ boundary := by
    intro w hw hequation
    rcases hequation with hleft | hright | hcoordinate
    · exact hcolumns w hw (Or.inl hleft)
    · exact hcolumns w hw (Or.inr hright)
    · have hclosure : w ∈ closure
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
        closure_mono (connectedComponentIn_subset _ _) hw
      obtain ⟨hcol, hproduct, _⟩ := closure_precedingTubeRectangle_bounds B hp hclosure
      rw [closure_Ioo hlr.ne] at hcol
      obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards w.re hcol
      have hrate := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) w.re
        (by rwa [(B.narrowing i).geometry.common_start])
      have hheight := (le_div_iff₀ hrate).mpr hproduct
      have hcoeff : factor * a ≤ a :=
        (mul_le_mul_of_nonneg_right hfactorOne ha.le).trans_eq (one_mul _)
      have hbound := hedge i hp w X₀ ((A.test i).path.rate (previousLevel p hp) z.re)
        (factor * a) hdep (hanchor.trans hcol.1) hstart
        (raiseComparisonThreshold_ready_base hready) hmargin
        ((le_max_right _ _).trans hslope) hheight hX₀ hrate₀
        (mul_nonneg hfactor ha.le) hcoeff hcoordinate
      have hamplitude : (factor * a) * Real.exp X₀ /
          (A.test i).path.rate (previousLevel p hp) z.re = factor * amplitude := by
        dsimp only [amplitude]
        ring
      rw [hamplitude] at hbound
      exact hbound.trans hboundary
  have hbound := htransfer i sign hp z left right B₁ hz hdep hcolumn hB₁ htransferGuards
    ((sub_le_self _ R.backstep_nonnegative).trans hanchor) factor κ θ boundary hfactor hfactorOne hκ hκsmall hθ hθdef.symm.le
    (zero_le_one.trans hboundary) hfrontier
  have hexponent : factor * amplitude * Real.sinh (κ / 2) * Real.cos θ =
      factor * c * (A.test i).path.joinCost (previousLevel p hp) z.re := by
    dsimp only [amplitude, c, X₀, FreePath.joinCost, FreePath.scale]
    ring
  rw [hexponent] at hbound
  exact hbound

end Hilbert16.PackageProofs.WideRectangleUpgrade
