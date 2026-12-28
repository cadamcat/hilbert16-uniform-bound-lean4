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
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryFunctionSourceConstruction`

One declaration of `Hilbert16.Blueprint.OrdinaryFunctionSources`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Filter Elimination

/-- The function constructor retains the same output field throughout: its
ordinary limit `g`, preassigned plans, full source capabilities and both
directions of actual evaluation access (the forward map with its factor
transport at every modulus, `PreparedScaleLossTransport`); its ordinary domain
is the old one cut to the real points of `U`, and its free domain is the old one.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–158,210–285,407–429,623–652. -/
def OrdinaryFunctionSourceConstruction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (U : Set (ComplexSpace n)) (G : ComplexSpace n → ℂ) (g : Space n → ℝ)
    (hg : AnalyticAt ℝ g b) (Q : RealPacketField Tag F n b) : Prop :=
  OrdinaryFunctionPacket P G g hg Q ∧ Q.core.realLift = P.core.realLift ∧
    Q.core.ordinaryDomain = P.core.ordinaryDomain ∩ {t | (fun j => (t j : ℂ)) ∈ U} ∧
    Q.core.freeDomain = P.core.freeDomain ∧
    Q.core.realDomain =
      P.core.realDomain ∩ {x | (fun j => (x (Fin.castAdd k j) : ℂ)) ∈ U} ∧
    (∃ limit : OrdinaryPacketLimit Q, limit.value = g) ∧
    (PlannedPacketEstimates P.data → Nonempty (PlannedPacketEstimates Q.data)) ∧
    Nonempty (PacketRepresentativeProjection P.core Q.core) ∧
    (∃ M : PreparedPacketEvaluationMap P.core Q.core, PreparedScaleLossTransport M) ∧
    (PacketSourceCapabilities P.core P.data →
      Nonempty (PacketSourceCapabilities Q.core Q.data)) ∧
    ((∀ c r s, (P.core.cutoff c).value r = (P.core.cutoff c).value s) →
      ∀ c r s, (Q.core.cutoff c).value r = (Q.core.cutoff c).value s)
