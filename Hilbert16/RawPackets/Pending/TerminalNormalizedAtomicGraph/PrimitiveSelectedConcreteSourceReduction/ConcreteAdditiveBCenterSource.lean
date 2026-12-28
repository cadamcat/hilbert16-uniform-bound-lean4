import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveBFiniteInnerKernel
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # A concrete plan on the infinite-ratio center source

The center data are chosen before the source kernel. The kernel keeps
the concrete plan of its library.
Source: 06-additive.tex:62–103; 10-terminal.tex:517–533,973–1029;
11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}

theorem infinite_ratio_center_source_with_forwardPlan (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ D : InfiniteRatioCenterData C x,
      ∃ Q : ResidualSourceKernel D.spec, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨D⟩ := infiniteRatioCenterData_exists C workingRoom x hx ratio
  obtain ⟨Q, hQ⟩ := residualSourceKernel_with_forwardPlan D.spec
  exact ⟨D, Q, hQ⟩

theorem infinite_ratio_center_source_with_concretePlan (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ D : InfiniteRatioCenterData C x,
      ∃ Q : ResidualSourceKernel D.spec, PrimitiveLibraryConcretePlanSources Q.library := by
  obtain ⟨D, Q, hQ⟩ := infinite_ratio_center_source_with_forwardPlan C workingRoom x hx ratio
  exact ⟨D, Q, hQ.concretePlans⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
