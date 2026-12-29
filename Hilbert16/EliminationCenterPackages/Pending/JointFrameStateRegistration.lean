import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.AvailabilityIngredients
/-! # Complete registration of native joint frame states

The selected availability contains exactly the planned chart states ready
for every member. Native anchor families register their actual evaluations
and bounds, retaining the whole state rather than only its tests and lifts.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–158;
11-counting.tex:838–871.
-/

noncomputable section
namespace Hilbert16.EliminationCenterPackages

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Registration in the native availability is equivalent to the complete
joint source-state condition. Source: 03-separation.tex:78–112. -/
def JointFrameStateRegistration (X : FrameDispersal E) (D : PacketData X.core) : Prop :=
  ∀ s : PacketPathState X.core,
    (∃ h : D.availability.History, D.availability.state h = s) ↔ JointGood X s

end Hilbert16.EliminationCenterPackages
