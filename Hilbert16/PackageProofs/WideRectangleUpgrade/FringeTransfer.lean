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
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.OuterPacket
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleComponent
import Hilbert16.PackageProofs.WideRectangleUpgrade.SlackTransfer
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
The actual raw preceding-fringe packet inherits the rectangle transfer.
Its proxy coordinate has half a unit of real slack and a uniformly bounded
phase, and the target lies in the component of its own real anchor.
Source payment and weighted edge bounds remain explicit.
Source: §3, lines 959–981 and 1009–1058.
-/

open Set Filter Hilbert16.Blueprint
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

/-- One common threshold and slope cutoff transfer paid rectangle bounds
to every actual raw admissible preceding-fringe target whose rectangle starts in the forward
window. Target admission, phase control and positive real slack follow from its actual geometry.
Source: 03-separation.tex:91–112,959–981,1009–1058. -/
theorem exists_dependent_precedingFringe_raw_rectangle_transfer
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W : ℝ} (hW : A.commonBound + 1 < W) :
    ∃ K : ℝ, 0 < K ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (z : ℂ) (left right B₁ : ℝ),
        z ∈ precedingFringeTargets B i sign hp →
        PrecedingTubeAdmissible A p i hp → z.re ∈ Ioo left right → 2 ≤ B₁ →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (A.test i).workingAnchor - R.backstep ≤ left →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ κ amplitude θ sourceBound boundary : ℝ,
          0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 →
          κ * (A.commonBound + 1 / 2) ≤ θ → 0 ≤ sourceBound → 0 ≤ boundary →
          (∀ side w, w ∈ U → w ∈ coupledDomain (B.narrowing i).geometry side p →
            ∀ q : Fin (G.packet i side).sourceCount,
              ‖Complex.exp (stripWeight κ (X₀ - 1) amplitude
                  (B.logarithm i (previousLevel p hp) w)) *
                ((G.packet i side).source q).value w‖ ≤ sourceBound) →
          (∀ w ∈ closure U,
            (w.re = left ∨ w.re = right ∨
              (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) w).im| = W) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) amplitude
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K * sourceBound) *
              Real.exp (-(amplitude * Real.sinh (κ / 2) * Real.cos θ)) := by
  have hWpos : 0 < W := by linarith [A.commonBound_positive]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [A.commonBound_positive]
  obtain ⟨K, hK, transfer, Mt, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_finite_rectangle_slack_transfer Q B (combineCoupledFarThreshold base B.far)
      hWpos hhalf hhalfW
  obtain ⟨component, Mc, _, _, htransferReady, hcomponent⟩ :=
    exists_dependent_precedingFringe_rectangle_component B Q transfer hW
  obtain ⟨far, Mg, _, _, hcomponentReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q component hWpos hhalf hhalfW
  let M : ℝ := max Mt (max Mc Mg)
  have hMtM : Mt ≤ M := le_max_left _ _
  have hMcM : Mc ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMgM : Mg ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, far, M, hMt.trans_le hMtM, hMt64.trans hMtM,
    fun i u h => (combineCoupledFarThreshold_ready
      (hbase i u (htransferReady i u (hcomponentReady i u h)))).1, ?_⟩
  intro i sign hp z left right B₁ hz hdep hcolumn hB₁ hguards hleft
  dsimp only
  intro κ amplitude θ sourceBound boundary hκ hA hθ hκθ hsourceBound hboundary hsource hfrontier
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  obtain ⟨hstart, hready, hmargin, hslope⟩ := hguards z.re ⟨hcolumn.1.le, hcolumn.2.le⟩
  have hmem : z ∈ U :=
    (hcomponent i sign hp z (Ioo left right) B₁ hz hdep hcolumn hB₁
      (hcomponentReady i z.re hready) hmargin (hMcM.trans hslope)).2.2
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hwidth := (A.test i).geometry.angular_width sign (previousLevel p hp) z hz.2.1.1
  have hscaled : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ A.commonBound :=
    ((le_div_iff₀ hrate).mp hwidth).trans (A.geometry_bound i)
  have hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re := by
    apply (le_div_iff₀ hrate).mpr
    linarith only [hscaled, hW, A.commonBound_positive]
  have hcoordinates := hgeometry i hp z hdep hstart hready hmargin (hMgM.trans hslope) hheight
  have hx : X₀ - 1 + (1 : ℝ) / 2 ≤ (B.logarithm i (previousLevel p hp) z).re := by
    have hreal := (abs_le.mp hcoordinates.2.1).1
    dsimp only [X₀]
    linarith only [hreal]
  have htriangle := abs_add_le
    ((B.logarithm i (previousLevel p hp) z).im -
      z.im * (A.test i).path.rate (previousLevel p hp) z.re)
    (z.im * (A.test i).path.rate (previousLevel p hp) z.re)
  rw [sub_add_cancel, abs_mul, abs_of_pos hrate] at htriangle
  have hphase : |(B.logarithm i (previousLevel p hp) z).im| ≤ A.commonBound + 1 / 2 := by
    linarith only [htriangle, hcoordinates.2.2.1, hscaled]
  have hy : |κ * (B.logarithm i (previousLevel p hp) z).im| ≤ θ := by
    rw [abs_mul, abs_of_pos hκ]
    exact (mul_le_mul_of_nonneg_left hphase hκ.le).trans hκθ
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u (hcomponentReady i u hr), hm, hMtM.trans hσ⟩
  have hcolumns : ∀ u ∈ Icc left right, (A.test i).workingAnchor - R.backstep ≤ u ∧
      B.far.threshold.Ready (A.test i).path u := fun u hu =>
    ⟨hleft.trans hu.1, (combineCoupledFarThreshold_ready
      (hbase i u (htransferReady i u (hcomponentReady i u (hguards u hu).2.1)))).2⟩
  have hbound := htransfer i hp left right X₀ B₁ (z.re : ℂ) (hcolumn.1.trans hcolumn.2)
    hdep htransferGuards hcolumns κ amplitude θ ((1 : ℝ) / 2) sourceBound boundary
    hκ hA hθ hhalf hsourceBound hboundary hsource hfrontier z (subset_closure hmem) hx hy
  rw [proxyValue_eq_raw_on_precedingFringe B hp hz
      ⟨hleft.trans hcolumn.1.le, B.far.packet_ready i z.re
        (hcolumns z.re ⟨hcolumn.1.le, hcolumn.2.le⟩).2⟩,
    show κ * ((1 : ℝ) / 2) = κ / 2 by ring] at hbound
  exact hbound

end Hilbert16.PackageProofs.WideRectangleUpgrade
