import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedSafeCuts
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FiniteAreaCorrection
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
import Hilbert16.Separation.Cauchy
/-!
# The weighted estimate on cuts with one common upper allowance

The same safe cuts stay within one common anchor allowance. The
full-domain maximum principle removes the individual preliminary
constants and yields one additive constant for every member and weight.
Source: 03-separation.tex:799–899,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The common starting allowance yields the weighted bound on actual
safe cuts whose positions are bounded uniformly relative to the anchors. -/
theorem leaf_bounded_weighted_cuts (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (preliminary : PreliminaryCoupledDecay G B)
    (Kstart : ℝ) (starts : ∀ i,
      (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + Kstart) :
    ∃ (M : ℝ) (left : ι → ℝ) (C₀ : ℝ), 0 ≤ M ∧ 0 ≤ C₀ ∧
      (∀ i, (A.test i).workingAnchor - R.backstep ≤ left i ∧
        left i ≤ (A.test i).workingAnchor + M ∧
        (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i ∧
        (B.narrowing i).geometry.commonStart < left i ∧
        BddAbove (leftProxyHeights B i (left i)) ∧
        (leftProxyHeights B i (left i)).Nonempty ∧
        0 ≤ sSup (leftProxyHeights B i (left i))) ∧
      ∀ i H, 0 < H → ∀ z ∈ B.domain i, left i < z.re →
        ‖B.value i z‖ ≤ Real.exp (C₀ + growth.constant * (B.scale i p z).re +
          max (H * sSup (leftProxyHeights B i (left i)))
            (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i z) := by
  obtain ⟨M, left, hM, hleft⟩ := leaf_bounded_safe_cuts Q hp B growth Kstart starts
  obtain ⟨K, hK, hcorrection⟩ := exists_finite_area_correction Q B ratios
  refine ⟨M, left, Real.log (1 + 2 * K), hM, Real.log_nonneg (by linarith), ?_, ?_⟩
  · intro i
    obtain ⟨hback, hupper, hstart, hnarrow, -, -, -, hbounded, hnonempty, hnonneg, -⟩ := hleft i
    exact ⟨hback, hupper, hstart, hnarrow, hbounded, hnonempty, hnonneg⟩
  · intro i H hH z hz hleftz
    obtain ⟨hback, hupper, hstart, hnarrow, hready, hregular, hsafe,
      hbounded, hnonempty, hnonneg, hfront⟩ := hleft i
    have hscale (w : ℂ) (hw : w ∈ B.domain i ∩ {w : ℂ | left i < w.re}) :
        0 ≤ (B.scale i p w).re := by
      apply proxy_scale_re_nonneg_on_cut_closure B growth i (left i) hstart hready
        ?_ (subset_closure hw)
      intro v hv
      exact proxy_scale_re_nonneg_on_cut_frontier B growth i (left i) hstart hready hsafe hfront hv
    have hactual := hcorrection i (left i) H growth.constant hH growth.constant_positive.le
      hregular.1 hback hscale
    apply norm_proxy_value_le_of_weighted_bound B i H growth.constant K
      (sSup (leftProxyHeights B i (left i)))
      (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) hK.le
    apply weightedValue_le_of_fixed_cut_data Q B growth ratios i (left i) H
      (sSup (leftProxyHeights B i (left i)))
      (K * Real.exp (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)))
      hH hnonneg (mul_nonneg hK.le (Real.exp_pos _).le) hstart hready hregular hsafe hfront
      ?_ (preliminary i) hactual.2.2 ⟨hz, hleftz⟩
    intro w hw hcolumn
    exact le_csSup hbounded ⟨w, hw, hcolumn, rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
