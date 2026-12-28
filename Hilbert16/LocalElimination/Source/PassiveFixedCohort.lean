import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.PassiveCohort
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartFixedRoomExists
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
/-! # A common chart inside the original primitive rooms

The restricted dispersals keep their actual fixed ordinary rooms,
original plans and common free slice.
Source: `04-calculus.tex:95–158,1107–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {I : Type} [Fintype I]

/-- The selected primitive packets share the actual reduced chart and
retain the fixed complex ordinary rooms of their original dispersals. -/
def PassiveFixedChartCohort
    (keep : Fin r ↪o Fin k) (E₀ : FlagChartExtension D)
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    (input : ∀ i, PrimitiveFlagMap (model i) D) (word : ∀ i, List (Fin (arity i)))
    (array : I → PairedArray m n b) : Prop :=
    ∃ (E : FlagChartExtension D) (V : Set (Space k)),
      E.Inside E₀ ∧ IsOpen V ∧ V ⊆ D.freeDomain ∧
      (∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V) ∧
      (ForwardFreeSet F b D.freeDomain → ForwardFreeSet F b V) ∧
      PrimitiveRooms.slice D keep (fun _ => 1) V ∧
      ∀ i, ∃ (Ei : FlagChartExtension D) (X : ChartDispersal (input i) (word i) (array i) Ei)
        (Q : ChartFramePacket (input i) (word i) E V),
        ConcreteChartDispersalOrigin X ∧ Q.core.tree.array = array i ∧
        Nonempty (ChartFrameCohortPlanTrace X Q) ∧
        ∃ O : Set (ComplexSpace n), ConcreteChartDispersalFixedRoom X O ∧ E.domain ⊆ O

end Hilbert16.LocalElimination

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.LocalElimination
open Refinement

end Hilbert16.CleanRoom
