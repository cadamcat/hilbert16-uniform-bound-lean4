import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCentralSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedFringeSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralWeightedOptimization
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FringeCutHeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FringeWeightedOptimization
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.LargeCentralSuppression
/-!
# Both slope regimes from one bounded weighted-cut construction

The left cuts, weighted estimate, central fraction and anchor clock are
consumed together, retaining the same proxy functions and source precision.
Source: 03-separation.tex:807–817,909–957,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- No second proxy witness is chosen in constructing the two suppression
records from the weighted estimate and the original bounded cuts. -/
theorem leaf_suppression_from_bounded_cuts (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (ratios : CoupledSourceRatios G B)
    (hp : 0 < p.val) (left : ι → ℝ) (C₀ L : ℝ) (hC₀ : 0 ≤ C₀)
    (hleft : ∀ i, (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i)
    (hnonempty : ∀ i, (leftProxyHeights B i (left i)).Nonempty)
    (hbound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + growth.constant * (B.scale i p a).re +
        max (H * sSup (leftProxyHeights B i (left i)))
          (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a))
    (hgap : ∀ i u, (A.test i).workingAnchor + L ≤ u → left i < u ∧
      4 * (A.test i).path.referenceLog p (left i) ≤ (A.test i).path.referenceLog p u)
    (hcentral : ∀ ρ : ℝ, 0 < ρ → ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i a, a ∈ centralCoupledTargets B i → H.Ready (A.test i).path a.re →
        left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i a)
    (offset : ℝ) (hanchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor) :
    Nonempty (BoundedSlopeSuppression G B) ∧ Nonempty (LargeSlopeCentralSuppression G B) := by
  have hstart (i : ι) : (A.test i).geometry.commonStart + 1 ≤ left i := by
    linarith [(A.test i).geometry_backstep, hleft i, growth.backstep_pos hp]
  obtain ⟨T, hT, hheight⟩ := hcentral (1 / 4) (by norm_num)
  obtain ⟨M, c, hM, hc, TL, hexprL, hlarge⟩ :=
    leaf_large_central_weighted_bound B ratios left C₀ growth.constant T hT
      hstart hheight hbound
  have large := leaf_large_central_suppression_of_weight B ratios hp
    C₀ growth.constant M c hC₀ growth.constant_positive.le hM hc TL hexprL
      (fun i a ha hr hslope => hlarge i hp a ha hr hslope)
  refine ⟨⟨{ fringe := ?_, central := ?_ }⟩, large⟩
  · intro M hM
    obtain ⟨TF, hexprF, hheightF⟩ := leaf_fringe_cut_clock_threshold B ratios hp left
      hnonempty L hgap offset hanchor clock M (1 / 4) hM (by norm_num)
    obtain ⟨cF, hcF, WF, hexprWF, hweightedF⟩ :=
      leaf_bounded_fringe_weighted_bound B ratios hp left C₀ growth.constant M hM
        TF hexprF hstart (fun i sign a ha hr hslope => hheightF i sign a ha hr hslope) hbound
    exact leaf_bounded_fringe_suppression_of_weight B ratios hp
      C₀ growth.constant M cF growth.constant_positive.le hcF WF hexprWF hweightedF
  · intro low high hlo horder
    obtain ⟨cC, hcC, WC, hexprWC, hweightedC⟩ :=
      leaf_bounded_central_weighted_bound B ratios left C₀ growth.constant T hT
        hstart hheight hbound low high hlo horder
    exact leaf_bounded_central_suppression_of_weight B ratios hp
      C₀ growth.constant low high cC growth.constant_positive.le hcC WC hexprWC
        (fun i a ha hr hlow hhi => hweightedC i hp a ha hr hlow hhi)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
