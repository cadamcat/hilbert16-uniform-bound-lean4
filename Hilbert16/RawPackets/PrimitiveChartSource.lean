import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
/-! # Primitive library sources of actual chart-frame fields

Source: 04-calculus.tex:90–158; 11-counting.tex:838–871.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The actual chart packet, its primitive library and canonical array are
retained together with the whole real field built from that packet. The
packet data are those of this chart realization, including a joint context.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
structure PrimitiveChartFieldConstruction {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : RealFlagCoordinates F n b)
    (P : RealPacketField (FlagLift F) F n b) where
  arity : ℕ
  kernel : ScalarKernel arity
  model : PrimitiveCertificate kernel
  library : RetestablePrimitiveLibrary model
  input : PrimitiveFlagMap model C
  word : List (Fin arity)
  extension : FlagChartExtension C
  freeRoom : Set (Space k)
  packet : ChartFramePacket input word extension freeRoom
  real : ∀ x ∈ packet.core.realDomain, (packet.core.realFunction x).im = 0
  field_eq : P = RealPacketField.ofCore packet.core packet.data real
  canonical_array : packet.core.tree.array =
    (library.packet m n k F b C input word).core.tree.array

/-- Retain the source before forgetting the actual packet's real field. -/
def PrimitiveChartFieldConstruction.ofPacket
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b}
    (library : RetestablePrimitiveLibrary model) (input : PrimitiveFlagMap model C)
    (word : List (Fin a)) (E : FlagChartExtension C) (V : Set (Space k))
    (Q : ChartFramePacket input word E V)
    (real : ∀ x ∈ Q.core.realDomain, (Q.core.realFunction x).im = 0)
    (canonical_array : Q.core.tree.array =
      (library.packet m n k F b C input word).core.tree.array) :
    PrimitiveChartFieldConstruction C (RealPacketField.ofCore Q.core Q.data real) where
  arity := a
  kernel := K
  model := model
  library := library
  input := input
  word := word
  extension := E
  freeRoom := V
  packet := Q
  real := real
  field_eq := rfl
  canonical_array := canonical_array

end Hilbert16.RawPackets
