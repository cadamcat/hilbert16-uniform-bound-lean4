import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
/-! # Probe chart path data -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply
open scoped Topology

open private probeOrdinary
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Chart paths along the probe ordinary interpolants on `X₀`. -/
private def ProbeChartPaths (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (P : ℕ → FreePath F) : Prop :=
  ∀ q, (P q).domain = (X₀.path q).domain ∧
    (P q).start < (X₀.path q).anchor - seedBackstep (X.plan R).working ∧
    (P q).anchor = (X₀.path q).anchor ∧
    (P q).freeLog = (X₀.path q).freeLog ∧
    (P q).uncappedAnchor = (X₀.path q).uncappedAnchor ∧
    (P q).smallestNode = (X₀.path q).smallestNode ∧
    ∀ u, (P q).start < u → ∀ l,
      ((P q).referenceBackground u l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q u) l

end Hilbert16.RawPackets.FrameDispersal
