import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBBudgetWithSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RecenteredSpec
/-! # Canonical residual additive kernels with retained library sources

The numerical room and its actual library are constructed from the analytic
specification, before choosing any original action cut or point.
Source: 06-additive.tex:62–103,129–170; 10-terminal.tex:973–1029.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PowerAnnuli

/-- A canonical independent additive kernel retains both its analytic
working bounds and the chart sources of its selected primitive library. -/
structure ResidualSourceKernel (S : AdditiveBSpec) where
  kernel : ScalarKernel (bDim S)
  certificate : AdditiveBCertificate kernel S
  layout : certificate.layout = additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
  stateRoom : UniformKernelStateRoom kernel
  sourceRoom : AdditiveBSourceRoom certificate
  unique : ∀ x ∈ kernel.domain, ∀ y : ℝ → ℝ,
    y 0 = layState S.slow.count S.left.count S.right.count S.ordinaryDimension x →
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula S x t (y t)) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius) →
    kernel.transfer x = y 1
  library : RetestablePrimitiveLibrary (.additiveB S certificate)
  sources : PrimitiveLibraryChartCohortSources library

/-- The admitted primitive exposes the same kernel, certificate, working
room and library selected by the source construction. -/
def ResidualSourceKernel.primitive {S : AdditiveBSpec} (Q : ResidualSourceKernel S) :
    AdmittedPrimitive (bDim S) where
  kernel := Q.kernel
  model := .additiveB S Q.certificate
  state_room := Q.stateRoom
  working_room := (additiveB_workingRoom_iff_source Q.certificate).mpr Q.sourceRoom
  library := Q.library

end Hilbert16.RawPackets.AdditiveBActionNormalization
