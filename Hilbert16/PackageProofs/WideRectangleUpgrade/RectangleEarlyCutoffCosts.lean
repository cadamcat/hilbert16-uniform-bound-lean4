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
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.InwardCutoffCosts
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleJoinCosts
/-!
Cutoffs whose first positive child precedes the current level have a
stronger exponential cost on the preceding rectangle. The inward source
restriction pays this cost, including any secondary cosine, before the
absolute preceding-coordinate error is applied.
Source: §3, lines 983–990.
-/

open Set Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceEnvelope
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual active cutoff in its signed coupled domain retains twice
its leading reference logarithm in the exponential cost. -/
theorem exists_active_cutoffSource_cost_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount)
        (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sign).sourceBand q)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism =
          .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → ∀ z : ℂ,
          z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (2 * (A.test i).path.referenceLog child z.re) ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨costFar, _, hcost⟩ :=
    exists_inward_cutoff_cost_threshold G Q G.sourcePrecision_positive
  let far := combineCoupledFarThreshold base costFar
  refine ⟨far, fun _ _ h => (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z hz hready hactive
  exact hcost i sign _ ((G.packet i sign).source q) (G.source_cost i sign q)
    rule r hrj hr hbefore cosineNode hlater hmechanism child hpositive hchildbefore z
    ((G.packet i sign).source_in_band q hactive)
    (activeSource_below_own_side Q hz hactive).le
    (combineCoupledFarThreshold_ready hready).2 hactive

/-- Early-child cutoffs pay the actual preceding exponential coordinate
divided by its rate, with coefficient one and common thresholds. -/
theorem exists_early_cutoffSource_preceding_proxy_bound (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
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
          (∀ l, l < child → F.coefficient r l = 0) → child < p → ∀ z : ℂ,
          z ∈ coupledDomain (B.narrowing i).geometry sign p →
          PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨costFar, hbase, hcost⟩ := exists_active_cutoffSource_cost_threshold Q base
  let level := max 1 ε
  let reference := enlargeCoupledFarThreshold costFar level
  obtain ⟨far, M, hM, hM64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q reference hW hε hεW
  refine ⟨far, M, hM, hM64,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base (hreferenceReady i u h)), ?_⟩
  intro i sign hp q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore hchildp z hz hdep hstart hready hmargin hslope hheight hactive
  have hreadyReference := hreferenceReady i z.re hready
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  have horder := referenceLog_antitone_of_enlarged_ready costFar
    (zero_le_one.trans (le_max_left _ _)) hreadyReference
  have hchildprev : child ≤ previousLevel p hp := by
    change child.val ≤ p.val - 1
    change child.val < p.val at hchildp
    omega
  have hlogOrder := horder hchildprev
  have hlog : ε ≤ (A.test i).path.referenceLog (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  have hrateOne : 1 ≤ (A.test i).path.rate (previousLevel p hp) z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons (previousLevel p hp)
    have h := raiseComparisonThreshold_level hreadyReference he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp (2 * (A.test i).path.referenceLog child z.re) := by
    apply Real.exp_le_exp.mpr
    linarith only [hre, hlog, hlogOrder]
  have hsource := hcost i sign q rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z ((B.narrowing i).coupled_subset sign hz)
    (raiseComparisonThreshold_ready_base hreadyReference) hactive
  exact (div_le_self (Real.exp_pos _).le hrateOne).trans (hexp.trans hsource)

end Hilbert16.PackageProofs.WideRectangleUpgrade
