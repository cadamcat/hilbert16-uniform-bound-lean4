import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.RawPackets.AdditiveLowRoomAdmissionSources
import Hilbert16.RawPackets.CanonicalLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # Explicit additive libraries from their proved concrete constructions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The constructed lateral, slow-coefficient and common-primitive
families retain sources on the same selected library. Forgetting the
extra concrete plan preserves its original explicit room bounds.
Source: 06-additive.tex:11–15,410–430,1065–1748; 10-terminal.tex:76–80. -/
theorem additiveA_middle_explicit_library_sources :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧
      AdditiveExplicitLibraryWithChartCohortSources κ := by
  obtain ⟨κ, hκ, hfamily⟩ := additive_a_library_family_explicit_with_concretePlanSources
  refine ⟨κ, hκ, ?_⟩
  intro S
  obtain ⟨L, A, P, B, hamp, hpar, hlib⟩ := hfamily S
  refine ⟨L, A, P, B, hamp, hpar, ?_⟩
  intro a K C hC
  obtain ⟨library, hsource⟩ := hlib a K C hC
  exact ⟨library, hsource.cohortSources⟩

end Hilbert16.RawPackets
