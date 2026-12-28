import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Data
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Limit
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Packet
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Planned
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Projection
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailData
/-!
# Ordinary function leaves with their source metadata

The function leaf of `G` is the analogue of the coordinate leaf
(OrdinaryPacketPackages/CoordinateSource.lean): the function core on the flag of
the given field, with its original raw representatives and its domains cut to
the inputs whose ordinary part lies in `U`; its packet data, limit,
representative projection, forward evaluation map and source capabilities
assemble into the function source construction.

Source: 04-calculus.tex:95–158,210–285,623–652; 05-elimination.tex:283–306.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination

/- Proof sketch. Form Input from the given holomorphic function and its real
restriction. Fix Q := RealPacketField.ofCore (I.core P) (I.data P) before any
source-capability input. Use Input.packet, limit, projection, map and
map_scaleLossTransport on that SAME data, with core_realDomain and the copied
cutoff values. Given old source capabilities afterwards, assemble Input.planned
and backgroundTailData on the already fixed Q.data. -/
/-- The ordinary function leaf of a function holomorphic near the germ point.
Source: 04-calculus.tex:95–158,210–285,623–652; 05-elimination.tex:283–306. -/
theorem packet_ordinary_function_source_proof {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (hbU : (fun j => (b j : ℂ)) ∈ U)
    (G : ComplexSpace n → ℂ) (hG : DifferentiableOn ℂ G U) (g : Space n → ℝ)
    (hg : AnalyticAt ℝ g b)
    (hreal : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ U → G (fun j => (t j : ℂ)) = (g t : ℂ)) :
    ∃ Q : RealPacketField Tag F n b, OrdinaryFunctionSourceConstruction P U G g hg Q := by
  let I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input n b := {
    domain := U
    isOpen := hU
    contains := hbU
    value := G
    analytic := Hilbert16.AdditivePrimitives.analyticOnNhd_of_differentiableOn_complexSpace hU hG
    realValue := g
    realAnalytic := hg
    real_eq := hreal }
  refine ⟨RealPacketField.ofCore (I.core P) (I.data P) (I.core_real_imaginary P), ?_⟩
  refine ⟨I.packet P (I.data P), rfl, rfl, rfl, I.core_realDomain P,
    I.limit P (I.data P), ?_, ⟨I.projection P⟩,
    ⟨I.map P, I.map_scaleLossTransport P⟩, ?_, I.cutoff_independent P⟩
  · intro E
    exact ⟨I.planned P E⟩
  · intro S
    exact ⟨⟨I.planned P S.planned,
      Hilbert16.OrdinaryPacketPackages.FunctionSource.backgroundTailData P I S.backgrounds⟩⟩

end Hilbert16.Blueprint.Packages
