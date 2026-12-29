import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBKernelWithSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
/-! # Independent residual kernels with their actual source libraries

The residual field first supplies its library constants. A smaller numerical
room then supplies the actual scalar kernel, flow identities, working room
and the source library of that same certificate, before any clock cuts.
Source: 06-additive.tex:129–170,1160–1169; 10-terminal.tex:973–1029.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PowerAnnuli
open scoped Topology

/-- The independent numerical kernel and its retained source data. -/
structure LargeInnerResidualSourceKernel (S : AdditiveBSpec) where
  room : AddBRoom S
  kernel : ScalarKernel (bDim S)
  certificate : AdditiveBCertificate kernel S
  layout_eq : certificate.layout =
    additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
  threshold_eq : certificate.threshold = room.thr
  amplitude_eq : certificate.amplitude = room.amp
  input_eq : certificate.inputRadius = room.inRad
  parameter_eq : certificate.parameterSlack = room.pSlack
  domain_eq : kernel.domain = room.domain
  transfer_eq : ∀ x ∈ kernel.domain, ∀ y : ℝ → ℝ, y 0 = addBState S x →
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula S x t (y t)) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius) →
    kernel.transfer x = y 1
  input_derivative : ∀ x ∈ kernel.domain,
    deriv (fun y => kernel.transfer (withStateB S x y)) (addBState S x) ≠ 0
  stateRoom : UniformKernelStateRoom kernel
  workingRoom : (PrimitiveCertificate.additiveB S certificate).WorkingRoom
  library : RetestablePrimitiveLibrary (.additiveB S certificate)
  sources : PrimitiveLibraryChartCohortSources library

/-- The admitted primitive uses this same kernel, certificate and library. -/
def LargeInnerResidualSourceKernel.primitive {S : AdditiveBSpec} (Q : LargeInnerResidualSourceKernel S) :
    AdmittedPrimitive (bDim S) :=
  ⟨Q.kernel, .additiveB S Q.certificate, Q.library, Q.stateRoom, Q.workingRoom⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
