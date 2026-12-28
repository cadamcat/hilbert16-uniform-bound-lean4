import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Envelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
/-!
# Source-ratio estimates at later working anchors

All supported sources, target regions and barrier comparisons retain their
physical values. Each numerical far threshold is transported separately.
Source: 03-separation.tex:522–557,713–760,959–977,1376–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}
  (G : CoupledFamily A E p ell) (d : ℝ) (hd : 0 ≤ d)

variable (B : CoupledProxyFamily G)
  (hnarrow : ∀ i, (B.narrowing i).geometry.commonStart <
    (A.test i).workingAnchor + d - R.backstep)

/-- Both slope regimes and full-source escape keep their original thresholds. -/
def shiftedRatios (ratios : CoupledSourceRatios G B) :
    CoupledSourceRatios (shiftedCoupled G d hd) (shiftedProxies G d hd B hnarrow) where
  far := shiftedFar G d hd ratios.far
  proxy_ready := ratios.proxy_ready
  comparison := ratios.comparison
  comparison_positive := ratios.comparison_positive
  fringe_comparison := ratios.fringe_comparison
  central_comparison := ratios.central_comparison
  bounded_slope := by
    intro ρ M hρ hM
    obtain ⟨c, hc, H, hready, hbound⟩ := ratios.bounded_slope ρ M hρ hM
    exact ⟨c, hc, shiftedFar G d hd H, hready, hbound⟩
  bounded_central_slope := by
    intro ρ low high hρ hlo horder
    obtain ⟨c, hc, H, hready, hbound⟩ :=
      ratios.bounded_central_slope ρ low high hρ hlo horder
    exact ⟨c, hc, shiftedFar G d hd H, hready, hbound⟩
  large_slope := by
    intro ρ hρ
    obtain ⟨M, c, hM, hc, H, hready, hbound⟩ := ratios.large_slope ρ hρ
    exact ⟨M, c, hM, hc, shiftedFar G d hd H, hready, hbound⟩
  escape := by
    intro L hL
    obtain ⟨H, hready, hbound⟩ := ratios.escape L hL
    exact ⟨shiftedFar G d hd H, hready, hbound⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
