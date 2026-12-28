import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.JointFrameStateRegistration
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
/-! # Registered native sources of a joint packet datum

A joint packet retains the native dispersal that constructed its datum.
Its core, entire datum, plan and members keep their original identities,
so complete native state registration applies to that same packet.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–158;
11-counting.tex:838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.EliminationCenterPackages

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- The native source and all its members belong to the same selected datum.
Completeness is supplied by its construction, before later finite requests.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–158. -/
def JointFrameRegisteredData {Cr : PacketCore (FlagLift F) F n b}
    (E : FlagChartExtension C) (D : PacketData Cr)
    (β : Type) (member : β → PacketCore (FlagLift F) F n b) : Prop :=
  ∃ J : FrameDispersal E, ∃ native : PacketData J.core,
    J.core = Cr ∧ HEq native D ∧ native.plan = J.plan ∧
    J.Member = β ∧ HEq J.member member ∧ JointFrameStateRegistration J native

end Hilbert16.EliminationCenterPackages
