import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundarySpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # An independent coordinate chart for the normalized mixed equation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

/-- A numerical chart supplies coordinates for the normalized equation.
The original kernel and each selected source keep their own domains.
Source: 10-terminal.tex:846–945,973–1029. -/
def referenceRoom : MixedRoom D.spec :=
  Classical.choose (MixedRoom.exists_le D.spec D.spec.profileRadius (D.spec.stateRadius/2)
    (D.spec.parameterRadius/2) 2 D.spec.profileRadius_positive
    (half_pos D.spec.stateRadius_positive) (half_lt_self D.spec.stateRadius_positive)
    (half_pos D.spec.parameterRadius_positive) (half_lt_self D.spec.parameterRadius_positive) (by norm_num [spec,mixedBoundarySpec]))

def referenceCertificate : MixedCertificate D.referenceRoom.kernel D.spec :=
  D.referenceRoom.certificate rfl

def referencePoint (x : Space a) : MixedPoint D.spec :=
  D.referenceCertificate.layout.symm (D.arguments x)

theorem reference_layout (x : Space a) :
    D.referenceCertificate.layout (D.referencePoint x) = D.arguments x :=
  D.referenceCertificate.layout.apply_symm_apply _

theorem referencePoint_analytic (x : Space a) : AnalyticAt ℝ D.referencePoint x :=
  (D.referenceCertificate.layout.symm.toContinuousLinearMap.analyticAt _).comp (D.arguments_analytic x)

theorem reference_parameters (x : Space a) :
    mixedBoundedWParameters D.referenceCertificate (D.referencePoint x) = D.parameters x := by
  unfold mixedBoundedWParameters
  rw [D.reference_layout]
  rfl

/-- Original admission gives the broad normalized coefficient bounds;
no numerical admission in the coordinate chart is asserted. -/
theorem reference_bounds {x : Space a} (hx : x ∈ K.domain) :
    0 < (D.referenceCertificate.layout (D.referencePoint x)).1 ∧
    0 ≤ (D.referenceCertificate.layout (D.referencePoint x)).2.1 ∧
    ‖(D.referenceCertificate.layout (D.referencePoint x)).2.2.1‖ < D.spec.profileRadius ∧
    ‖(D.referenceCertificate.layout (D.referencePoint x)).2.2.2.1‖ < D.spec.profileRadius ∧
    ‖(D.referenceCertificate.layout (D.referencePoint x)).2.2.2.2.2-D.spec.parameterCenter‖ < D.spec.parameterRadius := by
  rw [D.reference_layout]
  obtain ⟨_,_,_,_,_,_,_,he,hd,_,hη⟩ := (C.admitted x).mp hx
  exact ⟨(D.arguments_positive hx).1,(D.arguments_positive hx).2.le,
    he.trans C.amplitude_small,hd.trans C.amplitude_small,hη.trans C.parameterSlack_small⟩

end MixedBoundaryClockData
end Hilbert16.RawPackets
