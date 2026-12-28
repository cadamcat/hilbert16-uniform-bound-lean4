import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticPacket
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
/-!
# Retained regular analytic operations on actual packet operands

The operation is defined near its actual limiting argument tuple. This
includes regular unit inverses without a uniform complex argument disk.
Source: 04-calculus.tex:623–652; 05-elimination.tex:295–314.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RetestCompatibility

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The real field of the selected analytic packet, with that packet's
complete datum and its chosen path supply.
Source: 04-calculus.tex:623–652. -/
def analyticPacketRealField {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {A : PacketTuple C s}
    {B : ∀ i, PositivePacketEstimates (A.core i)} {H : RegularPacketOperation A B}
    (packet : AnalyticPacket H)
    (real : ∀ x ∈ packet.core.realDomain, (packet.core.realFunction x).im = 0) :
    RealPacketField Tag F n b where
  core := packet.core
  data := packet.data
  path_supply := packet.data.pathSupply
  value := fun x => (packet.core.realFunction x).re
  analytic := fun x hx =>
    (Complex.reCLM.analyticAt _).comp (packet.core.realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [packet.core.realFunction_identity x hx]
    exact Complex.ext rfl (by simpa using real x hx)

/-- The supplied context, each exact input core and full datum, and the
chosen analytic packet remain attached to the output field. The containing
recipe recursively supplies the context and input sources. The operation's
own open domain contains the actual limiting tuple; no room uniform across
operations, requests or fields is imposed.
Source: 04-calculus.tex:210–241,623–652; 05-elimination.tex:295–314. -/
structure AnalyticFieldConstruction {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : RealPacketField Tag F n b)
    (Y : Fin s → RealPacketField Tag F n b) (Q : RealPacketField Tag F n b) where
  tuple : PacketTuple C.core s
  input_core : ∀ i, tuple.core i = (Y i).core
  input_data : ∀ i, HEq (tuple.data i) (Y i).data
  input_paths : ∀ i, HEq (tuple.path_supply i) (Y i).path_supply
  bounds : ∀ i, PositivePacketEstimates (tuple.core i)
  operation : RegularPacketOperation tuple bounds
  packet : AnalyticPacket operation
  real : ∀ x ∈ packet.core.realDomain, (packet.core.realFunction x).im = 0
  field_identity : Q = analyticPacketRealField packet real

end Hilbert16.RetestCompatibility
