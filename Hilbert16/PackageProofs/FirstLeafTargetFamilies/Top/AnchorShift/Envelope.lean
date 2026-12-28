import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Shifted
/-!
# Source envelopes at later working anchors

The numerical thresholds and supported source values and costs are unchanged.
Source: 03-separation.tex:765–794,959–977,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}
  (G : CoupledFamily A E p ell) (d : ℝ) (hd : 0 ≤ d)

/-- A common anchor shift preserves every physical readiness condition. -/
def shiftedFar (H : CoupledFarThreshold G) :
    CoupledFarThreshold (shiftedCoupled G d hd) where
  threshold := H.threshold
  expressions := H.expressions
  packet_ready := H.packet_ready

/-- The original full-domain envelope serves the same sources after shifting. -/
def shiftedEnvelope (S : CoupledSourceEnvelope G) :
    CoupledSourceEnvelope (shiftedCoupled G d hd) where
  far := shiftedFar G d hd S.far
  costConstant := S.costConstant
  costConstant_positive := S.costConstant_positive
  amplitude := S.amplitude
  amplitude_positive := S.amplitude_positive
  double_exponential := S.double_exponential
  spare_cost := S.spare_cost

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift
