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
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.RawPackets.CanonicalLibraryAdmissionSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Explicit low-room additive libraries with retained chart sources

The uniform room fraction is selected with the source-bearing library family
before a room or kernel certificate. Each low room keeps its actual selected
library and its chart source together.
Source: `06-additive.tex:11–15,410–430`; `10-terminal.tex:76–80,316–330`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.BoxKernels

/-- The early explicit additive family retains sources on the libraries
selected for its actual low rooms.
Source: `06-additive.tex:11–15,410–430`; `10-terminal.tex:76–80,316–330`. -/
def AdditiveExplicitLibraryWithChartCohortSources (κ : Elimination.AdditiveARoomData → ℝ) : Prop :=
  ∀ S : AdditiveASpec, ∃ (L : Elimination.AdditiveALateralLinearization S)
    (A' : Elimination.AdditiveASlowCoefficientLibrary L)
    (P' : Elimination.AdditiveACommonPrimitives A') (B : Elimination.AdditiveALibrarySize P'),
    κ (Elimination.additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤
      B.amplitude ∧
    κ (Elimination.additiveARoomData S) * S.parameterRadius ≤ B.parameterRadius ∧
    ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
      ∃ L : RetestablePrimitiveLibrary (.additiveA S C), PrimitiveLibraryChartCohortSources L

/-- The early explicit additive family retains sources on the libraries
selected for its actual low rooms.
Source: `06-additive.tex:11–15,410–430`; `10-terminal.tex:76–80,316–330`. -/
theorem exists_additive_explicit_library_with_chartCohortSources :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧
      AdditiveExplicitLibraryWithChartCohortSources κ :=
  additive_a_library_family_explicit_with_chartCohortSources

/-- The early explicit additive family retains sources on the libraries
selected for its actual low rooms.
Source: `06-additive.tex:11–15,410–430`; `10-terminal.tex:76–80,316–330`. -/
theorem add_low_library_with_chartCohortSources (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D)
    (hlib : AdditiveExplicitLibraryWithChartCohortSources κ) (S : AdditiveASpec) :
    ∃ thr₀ : ℝ, 1 < thr₀ ∧ ∀ thr (h1 : 1 < thr), thr₀ ≤ thr →
      ∃ L : RetestablePrimitiveLibrary
        (.additiveA S (AddRoom.ofLow S κ hκ thr h1).certificate),
        PrimitiveLibraryChartCohortSources L := by
  obtain ⟨L, A', P', B, hBa, hBp, hB⟩ := hlib S
  refine ⟨max 2 B.threshold, by have := le_max_left 2 B.threshold; linarith, fun thr h1 hthr => ?_⟩
  refine hB _ _ _ ⟨(le_max_right _ _).trans hthr, ?_, ?_⟩
  · show addLowFrac κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤
      B.amplitude
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_) hBa
    exact (lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive).le
  · exact (min_le_left _ _).trans hBp

end Hilbert16.RawPackets
