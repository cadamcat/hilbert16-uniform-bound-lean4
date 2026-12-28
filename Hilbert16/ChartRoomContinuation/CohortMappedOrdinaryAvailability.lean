import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RepresentativeProjections
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortOrdinaryOperandGerms
import Hilbert16.ChartRoomContinuation.MappedOperandRawOverlap
import Hilbert16.ChartRoomContinuation.RawValuesOnOverlaps
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
/-! # Availability of an ordinary raw representative at a new mark -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
  Hilbert16.OrdinaryPacketPackages.FunctionSource

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the same independent input, an old representative of an ordinary
operation and a new representative of its context suffice to read the
ordinary operation at the new mark. Source: `04-calculus.tex:95–109,223–241,623–652`. -/
def OrdinarySourceRawAvailability (P Q : PacketCore Tag F n b)
    (sign : Bool) (α : PacketLabel m) (old new : Tag) (x : ComplexSpace (n + k)) : Prop :=
  Nonempty (RepresentativeAt (Q.raw sign α) old x) →
    Nonempty (RepresentativeAt (P.raw sign α) new x) →
      Nonempty (RepresentativeAt (Q.raw sign α) new x)

/-- The literal ordinary-function constructor retains the required
context representative with its restriction on the ordinary argument.
Source: `04-calculus.tex:95–109,223–241,623–652`. -/
theorem literalOrdinaryOperand_rawAvailability (P : RealPacketField Tag F n b) (I : Input n b)
    (sign : Bool) (α : PacketLabel m) (old new : Tag) (x : ComplexSpace (n + k)) :
    OrdinarySourceRawAvailability P.core (I.core P) sign α old new x := by
  rintro ⟨r⟩ ⟨q⟩
  exact ⟨⟨q.representative, ⟨q.contains, r.contains.2⟩, q.same_lift⟩⟩

/-- The projected old representative gives a context germ at the new mark.
Pointwise availability for the ordinary operation then gives its germ there
by the common ordinary formula. Source: `04-calculus.tex:95–109,223–241,623–652`. -/
theorem ordinaryFunctionSource_sampleGermCopies_of_available
    {P Q : RealPacketField Tag F n b} {U : Set (ComplexSpace n)} {G : ComplexSpace n → ℂ}
    {g : Space n → ℝ} {hg : AnalyticAt ℝ g b}
    (source : OrdinaryFunctionSourceConstruction P U G g hg Q)
    (sign : Bool) (α : PacketLabel m) (old new : Tag) (x : ComplexSpace (n + k))
    (context : SampleGermCopies (P.core.raw sign α) old new x)
    (available : OrdinarySourceRawAvailability P.core Q.core sign α old new x) :
    SampleGermCopies (Q.core.raw sign α) old new x := by
  obtain ⟨packet, _, _, _, _, _, _, ⟨projection⟩, _⟩ := source
  let project := projection.raw sign α
  intro r
  obtain ⟨q, _⟩ := context ⟨project.representative r.representative,
    project.domain r.representative r.contains, (project.tag r.representative).trans r.same_lift⟩
  obtain ⟨u⟩ := available ⟨r⟩ ⟨q⟩
  exact ⟨u, (ordinaryFunctionPacket_rawValuesAgree P Q G g hg packet sign α).germ r u⟩

#print axioms literalOrdinaryOperand_rawAvailability
#print axioms ordinaryFunctionSource_sampleGermCopies_of_available

end Hilbert16.FramePolynomial.ChartRoomAssembly
