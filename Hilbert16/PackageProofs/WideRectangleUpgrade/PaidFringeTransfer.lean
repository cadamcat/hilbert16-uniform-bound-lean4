import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.FringeTransfer
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleComponent
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectanglePayment
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleSourceCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
All actual sources are paid in the finite rectangle transfer to a raw
dependent preceding fringe. One positive weight amplitude and one common
additive constant precede the target, columns and weight frequency.
The remaining inputs are closed-column admission and five weighted edge
bounds. Source: §3, lines 983–1058.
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

/-- One fixed amplitude, and every nonnegative contraction of it, gives
the actual raw fringe transfer with every source paid. Only closed-column
guards and weighted bounds on the five possible edge equations remain. -/
theorem exists_dependent_precedingFringe_paid_rectangle_transfer
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) {W : ℝ} (hW : A.commonBound + 1 < W) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
      ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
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
        let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
        ∀ factor κ θ boundary : ℝ, 0 ≤ factor → factor ≤ 1 →
          0 < κ → κ ≤ 3 / 4 → θ < Real.pi / 2 →
          κ * (A.commonBound + 1 / 2) ≤ θ → 0 ≤ boundary →
          (∀ w ∈ closure U,
            (w.re = left ∨ w.re = right ∨
              (B.logarithm i (previousLevel p hp) w).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) w).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) w).im| = W) →
            ‖B.value i w‖ * Real.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
              (B.logarithm i (previousLevel p hp) w)).re ≤ boundary) →
          ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
            (boundary + K) *
              Real.exp (-(factor * amplitude * Real.sinh (κ / 2) * Real.cos θ)) := by
  have hWpos : 0 < W := by linarith [A.commonBound_positive]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalfW : (1 : ℝ) / 2 < W := by linarith [A.commonBound_positive]
  obtain ⟨Kt, hKt, transfer, Mt, hMt, hMt64, hbase, htransfer⟩ :=
    exists_dependent_precedingFringe_raw_rectangle_transfer Q B base hW
  obtain ⟨a, ha, far, Mp, _, _, htransferReady, hpaid⟩ :=
    exists_preceding_rectangle_paid_sources Q B transfer hWpos hhalf hhalfW
  let M := max Mt Mp
  refine ⟨Kt * G.commonBound, a, mul_pos hKt G.commonBound_positive, ha, far, M,
    hMt.trans_le (le_max_left _ _), hMt64.trans (le_max_left _ _),
    fun i u h => hbase i u (htransferReady i u h), ?_⟩
  intro i sign hp z left right B₁ hz hdep hcolumn hB₁ hguards hwleft
  dsimp only
  intro factor κ θ boundary hfactor hfactorOne hκ hκsmall hθ hκθ hboundary hfrontier
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) z.re
  let amplitude := a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) z.re
  let U := connectedComponentIn
    (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) (z.re : ℂ)
  have hleft := hguards left ⟨le_rfl, (hcolumn.1.trans hcolumn.2).le⟩
  have hcommonLeft : (A.test i).geometry.commonStart < left :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign
      (real_mem_coupled_domain (B.narrowing i).geometry sign p left hleft.1))
  have hsource : ∀ side w, w ∈ U →
      w ∈ coupledDomain (B.narrowing i).geometry side p →
      ∀ q : Fin (G.packet i side).sourceCount,
        ‖Complex.exp (stripWeight κ (X₀ - 1) (factor * amplitude)
            (B.logarithm i (previousLevel p hp) w)) *
          ((G.packet i side).source q).value w‖ ≤ G.commonBound := by
    intro side w hw hside q
    have hrectangle : w ∈ precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W :=
      connectedComponentIn_subset _ _ hw
    obtain ⟨hstart, hready, hmargin, hslope⟩ :=
      hguards w.re ⟨hrectangle.2.1.1.le, hrectangle.2.1.2.le⟩
    have hpayment := (hpaid i side hp q left z.re κ w hcommonLeft hleft.2.1 hcolumn.1.le
      hrectangle.2.1.1.le hκ.le hκsmall hside hdep hstart hready hmargin
      ((le_max_right _ _).trans hslope) hrectangle.2.2.1.le hrectangle.2.2.2.1.le).1
    apply norm_exp_weight_mul_proxy_source_le_commonBound B hside
    intro hactive
    have hcost : 0 ≤ G.sourcePrecision / 2 * ((G.packet i side).source q).cost w :=
      mul_nonneg (div_nonneg G.sourcePrecision_positive.le (by norm_num))
        (proxy_source_cost_positive B hside hactive).le
    have hlinear : (stripWeight κ (X₀ - 1) (factor * amplitude)
        (B.logarithm i (previousLevel p hp) w)).re =
        factor * (stripWeight κ (X₀ - 1) amplitude
          (B.logarithm i (previousLevel p hp) w)).re := by
      rw [stripWeight_re, stripWeight_re]
      ring
    rw [hlinear]
    exact (mul_le_mul_of_nonneg_left (hpayment hactive) hfactor).trans
      ((mul_le_mul_of_nonneg_right hfactorOne hcost).trans_eq (one_mul _))
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz.1⟩
  have hA : 0 ≤ amplitude := div_nonneg
    (mul_nonneg ha.le (Real.exp_pos _).le) hrate.le
  have htransferGuards : ∀ u ∈ Icc left right,
      (B.narrowing i).geometry.commonStart < u ∧ transfer.threshold.Ready (A.test i).path u ∧
      (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
      Mt ≤ precedingSlope (A.test i).path p hp u := by
    intro u hu
    obtain ⟨hs, hr, hm, hσ⟩ := hguards u hu
    exact ⟨hs, htransferReady i u hr, hm, (le_max_left _ _).trans hσ⟩
  exact htransfer i sign hp z left right B₁ hz hdep hcolumn hB₁ htransferGuards hwleft
    κ (factor * amplitude) θ G.commonBound boundary hκ (mul_nonneg hfactor hA)
    hθ hκθ G.commonBound_positive.le
    hboundary hsource hfrontier

end Hilbert16.PackageProofs.WideRectangleUpgrade
