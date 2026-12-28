import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.WideRectangleUpgrade.BoundaryFreeIdentity
import Hilbert16.PackageProofs.WideRectangleUpgrade.BoundaryFreeTube
import Hilbert16.PackageProofs.WideRectangleUpgrade.EntireCapDefs
import Hilbert16.PackageProofs.WideRectangleUpgrade.EntireCappedTube
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.UncappedTubeGeometry
/-!
Closed preceding tubes for all original free continuation rules have
uniform real and phase accuracy. They lie in the actual proxy domain,
are central for the current coordinate, and their two angular walls
miss the rectangle phase strip. The original rule and real margin are
kept explicit.
Source: §2, lines 288–336; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.BoundedSlopeSuppression

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual closed boundary-free tube is admitted and central for
the current coordinate, with both angular walls outside the phase strip. -/
theorem exists_boundary_preceding_free_tube_geometry (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t terminal : Fin k) (depth : ℕ) (x₀ : ℝ),
        F.freeNode t = previousLevel p hp → depth ≤ m → 0 < x₀ →
        (∀ w ∈ (A.test i).path.domain, (A.test i).path.freeLog w t =
          ((Complex.exp^[depth]) (Complex.exp ((A.test i).path.freeLog w terminal) ^ 2)) ^ 2 +
            (x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ))) →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨central, M, hM, hM16, hbase, hcentral⟩ :=
    exists_proxy_closed_tube_central_threshold B base hW
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  obtain ⟨far, hcentralReady, hprevious⟩ :=
    exists_boundary_preceding_free_tube_approximation B Q central hW.le hε
  refine ⟨far, M, hM, hM16, fun i u h => hbase i u (hcentralReady i u h), ?_⟩
  intro i hp t terminal depth x₀ ht hdepth hx₀ hrule z hstart hready hmargin hslope hheight
  obtain ⟨hz, hcurrent⟩ := hcentral i hp z hstart (hcentralReady i z.re hready) hslope hheight
  obtain ⟨_, hreal, hphase⟩ :=
    hprevious i hp t terminal depth x₀ ht hdepth hx₀ hrule z hz hready hmargin hheight
  refine ⟨hz, hreal, hphase, ⟨hz, hcurrent⟩, ?_⟩
  intro hwall
  exact abs_phase_gt_of_tube_wall (rate_pos_of_proxy_mem B (previousLevel p hp) hz) hεW hwall hphase

/-- A single permitted threshold and slope cutoff work for every original
free-node rule, including families whose recursion branch varies. The
source rule supplies the adjacent indices and the finite tower-depth bound. -/
theorem exists_preceding_free_tube_geometry_of_rule (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 16 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t : Fin k) (seq : FlagSequence F) (q : ℕ)
        (backstep : ℝ) (tuning : Fin k → ℝ),
        F.freeNode t = previousLevel p hp →
        FreeNodeRule seq q (A.test i).path backstep tuning t →
        ∀ z : ℂ, (B.narrowing i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨uncapped, Mu, hMu, hMu16, hbase, huncapped⟩ :=
    exists_uncapped_preceding_free_tube_geometry B base hW hε hεW
  obtain ⟨capped, Mc, _, _, huncappedReady, hcapped⟩ :=
    exists_entire_capped_preceding_free_tube_geometry B Q uncapped hW hε hεW
  obtain ⟨far, Mb, _, _, hcappedReady, hboundary⟩ :=
    exists_boundary_preceding_free_tube_geometry B Q capped hW hε hεW
  let M := max Mu (max Mc Mb)
  have hUM : Mu ≤ M := le_max_left _ _
  have hCM : Mc ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBM : Mb ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨far, M, hMu.trans_le hUM, hMu16.trans hUM,
    fun i u h => hbase i u (huncappedReady i u (hcappedReady i u h)), ?_⟩
  intro i hp t seq q backstep tuning ht hrule z hstart hready hmargin hslope hheight
  have htval : (F.freeNode t).val = p.val - 1 := congrArg Fin.val ht
  rcases hrule with hlast | hadjacent | hboundaryRule
  · have hlastIndex := hlast.1
    have hpLast := p.isLt
    omega
  · obtain ⟨next, hnextIndex, hcases⟩ := hadjacent
    have hnext : F.freeNode next = p := by
      apply Fin.ext
      omega
    rcases hcases with huncappedRule | hcappedRule
    · obtain ⟨_, hgap, _, hidentity⟩ := huncappedRule
      exact huncapped i hp t next _ ht hnext hgap.le hidentity z hstart
        (huncappedReady i z.re (hcappedReady i z.re hready)) (hUM.trans hslope) hheight
    · obtain ⟨d, child, howner, hη, _, _, _, _, hx₀, hidentity⟩ := hcappedRule
      let gap := Real.log (seq.scale q (F.freeNode t)) - Real.log (seq.scale q (F.freeNode next))
      let y₀ := tuning t * seq.scale q (F.freeNode child)
      let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
      have hchild : p ≤ F.freeNode child := by
        have horder := howner.2.2.1
        change (F.freeNode t).val < (F.freeNode child).val at horder
        change p.val ≤ (F.freeNode child).val
        omega
      have hcapIdentity : ∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            entireCappedGap ((x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
              ((tuning t : ℂ) * Complex.exp ((A.test i).path.freeLog w child)) := by
        intro w hw
        exact hidentity w hw
      exact hcapped i hp t next child x₀ (tuning t) ht hnext hchild hx₀ hη hcapIdentity z hstart
        (hcappedReady i z.re hready) hmargin (hCM.trans hslope) hheight
  · obtain ⟨length, chain, terminal, _, _, _, hchain, hx₀, _, hidentity⟩ := hboundaryRule
    have hdepth : length - 1 ≤ m := by
      have hbound := (leading_chain_order_and_length chain hchain).2
      omega
    exact hboundary i hp t terminal (length - 1) _ ht hdepth hx₀ hidentity z hstart hready hmargin
      (hBM.trans hslope) hheight

end Hilbert16.PackageProofs.WideRectangleUpgrade
