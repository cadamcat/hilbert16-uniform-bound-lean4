import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # The fixed box and keep criterion of a joint chart plan -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The raised joint plan with its fixed open germ box and its room-keeping
criterion. Source: `04-calculus.tex:46–77`; `11-counting.tex:838–871`. -/
def JointFramePlanRoomProvenance
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension Cr}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr}
    {word₀ : List (Fin a₀)} {V : Set (Space k)}
    (Q₀ : ChartFramePacket A₀ word₀ E V) {β : Type} [Finite β]
    (member : β → PacketCore (OneRateLayers.FlagLift F) F n b)
    (Q : ChartFramePacket A₀ word₀ E V) : Prop :=
  letI := Fintype.ofFinite β
  ∃ (B : Set (ComplexSpace n)) (p : ℕ)
    (rooms : PacketRequest m n k b → OrdinaryRoom n b)
    (side : PacketRequest m n k b → ℝ)
    (small : ∀ R, (rooms R).smaller ⊆ (raisePlan p Q₀.data.plan R).working.ordinary.smaller)
    (large : ∀ R, (rooms R).larger ⊆ (raisePlan p Q₀.data.plan R).working.ordinary.larger),
    IsOpen B ∧ complexify b ∈ B ∧
    HEq Q.data.plan
      (fun R => roomPlan Q₀.core member R (raisePlan p Q₀.data.plan R)
        (rooms R) (small R) (large R) (side R)) ∧
    HEq Q.data.familyRooms
      (fun (R : PacketRequest m n k b) (κ : Type)
        (A : ControlledPacketTests F b
          (reroom (raisePlan p Q₀.data.plan R).working (rooms R) (side R)) κ) =>
        Q₀.data.familyRooms (OneRateLayers.raiseRequestJetOrder R p) κ
          (reroomFamilyDown A (large R))) ∧
    (∀ R, (rooms R).larger ⊆ B) ∧
    (∀ R, (raisePlan p Q₀.data.plan R).working.ordinary.larger ⊆ B →
      OrdinaryRoomFits (jointFrameCore Q₀.core member)
        (PacketRequest.empty (raisePlan p Q₀.data.plan R).working.ordinary)
        { (raisePlan p Q₀.data.plan R).working with ordinaryDomainRequirements := [] } →
      rooms R = (raisePlan p Q₀.data.plan R).working.ordinary)

end Hilbert16.RawPackets
