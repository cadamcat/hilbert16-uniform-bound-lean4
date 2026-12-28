import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.CommonAllowance
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Control
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Envelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Proxies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Ratios
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Suppression
import Hilbert16.Separation.WideRectanglePackage
/-!
# Wide-rectangle upgrade from a common proxy-start allowance

One common anchor shift supplies the exact start hypothesis. The physical
source, proxy and suppression data are retained, and the raw upgrade returns
to the original family with a larger common margin.
Source: 03-separation.tex:959–1058,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The existing rectangle theorem is used only after its start and free-rule
hypotheses have been supplied on the same reanchored construction. -/
theorem upgrade_from_start_allowance (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (source : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (bounded : BoundedSlopeSuppression G B)
    (central : LargeSlopeCentralSuppression G B) (K : ℝ)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) :
    Nonempty (PrecedingTransitionUpgrade G B) := by
  let d := max 0 K + R.backstep + 1
  have hd : 0 ≤ d := by
    dsimp only [d]
    linarith [le_max_left (0 : ℝ) K, R.backstep_nonnegative]
  have hnarrow (i : ι) : (B.narrowing i).geometry.commonStart <
      (A.test i).workingAnchor + d - R.backstep := by
    dsimp only [d]
    linarith [starts i, le_max_right (0 : ℝ) K]
  have hstart (i : ι) : (B.narrowing i).geometry.commonStart ≤
      ((shiftedFamily A d hd).test i).workingAnchor := by
    change (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + d
    linarith [hnarrow i, R.backstep_nonnegative]
  obtain ⟨upgrade⟩ := Packages.separation_wide_rectangle_upgrade_proof (shiftedCoupled G d hd)
    (shiftedControl G d hd Q) (shiftedEnvelope G d hd source)
    (shiftedProxies G d hd B hnarrow) (shiftedGrowth G d hd B growth hnarrow)
    (shiftedRatios G d hd B hnarrow ratios) (shiftedBounded G d hd B hnarrow bounded)
    (shiftedCentral G d hd B hnarrow central) hstart
    (preceding_free_rules (shiftedFamily A d hd) p)
  exact ⟨upgradeToOriginal G d hd B hnarrow upgrade⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
