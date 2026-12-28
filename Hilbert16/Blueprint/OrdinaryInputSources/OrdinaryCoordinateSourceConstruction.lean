import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryCoordinateSourceConstruction`

One declaration of `Hilbert16.Blueprint.OrdinaryInputSources`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Elimination

/-- The coordinate constructor retains the same output field throughout:
its ordinary limit, preassigned plans, full source capabilities and both
directions of actual evaluation access. The backward map stores ORIGINAL
representatives, rather than inferring them from coordinate values. Forward,
every determination of a raw of the field is a determination of the
coordinate's raw at the same label, available at the same points: the
constructor copies the original raw representative types and their domains,
and a raw label is a local function fixed by its retained determination.
Source: 04-calculus.tex:93–99,95–158,210–285,623–652; 03-separation.tex:66–70. -/
def OrdinaryCoordinateSourceConstruction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (j : Fin n)
    (Q : RealPacketField Tag F n b) : Prop :=
  OrdinaryCoordinatePacket P j Q ∧ Q.core.realLift = P.core.realLift ∧
    Q.core.realDomain = P.core.realDomain ∧
    (∃ limit : OrdinaryPacketLimit Q, limit.value = fun t => t j) ∧
    (PlannedPacketEstimates P.data → Nonempty (PlannedPacketEstimates Q.data)) ∧
    Nonempty (PacketRepresentativeProjection P.core Q.core) ∧
    Nonempty (PreparedPacketEvaluationMap P.core Q.core) ∧
    (PacketSourceCapabilities P.core P.data →
      Nonempty (PacketSourceCapabilities Q.core Q.data)) ∧
    ∀ (sign : Bool) (α : PacketLabel m) (r : (P.core.raw sign α).Representative),
      ∃ s : (Q.core.raw sign α).Representative,
        (Q.core.raw sign α).tag s = (P.core.raw sign α).tag r ∧
          (P.core.raw sign α).domain r ⊆ (Q.core.raw sign α).domain s
