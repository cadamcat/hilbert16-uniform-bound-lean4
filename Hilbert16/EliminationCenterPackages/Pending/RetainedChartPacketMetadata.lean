import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketPlanTrace
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
/-! # Source metadata of a selected chart packet

The packet remains an explicit operand when its original shrink and
complete restricted source are retained through a finite cohort.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OneRateLayers.ChartDispersal
open Set Hilbert16.Blueprint Hilbert16.RawPackets Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}

/-- The exact restricted source, its complete datum and its stronger
response recipe belong to this selected packet. The free-room parameter
is independent of the shrink so a trace can retain their equality.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
def RetainedChartPacketSourceMetadata (X : ChartDispersal A word array E)
    (S : X.toFlagRawJet.ChartShrink E') (Q : ChartFramePacket A word E' V) : Prop :=
    ∃ Y : ChartDispersal A word array E',
      Y.freeDomain = V ∧ Y.toFlagRawJet = S.jet ∧
      HEq Y.plan (X.restrictPlan S) ∧ Y.growthBound = X.growthBound ∧
      Y.growthJetOrder = X.growthJetOrder ∧ Y.growthSideWeight = X.growthSideWeight ∧
      RetainedChartCohortPlannedResponses Y.toFlagRawJet Y.nodes_pos Y.plan Y.growthBound ∧
      (∀ sign α (r : (Y.toFlagRawJet.raw sign α).Representative) (t : FlagLift F) x,
        x ∈ (Y.toFlagRawJet.raw sign α).domain r →
          ∃ s, (Y.toFlagRawJet.raw sign α).tag s = t ∧
            x ∈ (Y.toFlagRawJet.raw sign α).domain s) ∧
      Q.core = Y.core ∧ HEq Q.data.plan Y.plan ∧
      HEq Q.data.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (Y.plan R).working ι) =>
        ∀ i, ChartTestRooms E' (T.test i)) ∧ Q.core.tree.array = array ∧
      (∀ t, Q.core.transitionDomains t = []) ∧
      (∀ x, Q.core.labelDomains x = []) ∧
      (∀ u, Q.core.useDomains u = []) ∧ Q.growthBound = Y.growthBound ∧
      Q.growthJetOrder = Y.growthJetOrder ∧ Q.growthSideWeight = Y.growthSideWeight ∧
      CertifiedFamilyStartRestrictions Q.data.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains Q.data.uniform_forward_anchors ∧
      Q.data.uniform_forward_anchors.growthBound = Y.growthBound ∧
      HEq Q.data.planned_response (suppliedFreePlannedResponse Y) ∧
      RetainedChartFrameCohortResponses Q.regular Q.core Q.data.plan Q.data.familyRooms Q.growthBound ∧
      ∃ W : PacketRegimeWitness Y.core,
        HEq Q.data (suppliedFreePacketDataOf Y W) ∧ RegisteredRetainedSourceResponses Y W

end Hilbert16.OneRateLayers.ChartDispersal
