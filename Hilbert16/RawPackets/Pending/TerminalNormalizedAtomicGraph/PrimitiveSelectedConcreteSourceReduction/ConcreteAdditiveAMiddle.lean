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
import Hilbert16.RawPackets.CanonicalLibraryConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # First-additive middle libraries with concrete plan sources

The explicit fraction and the low room are chosen before the cut. The
selected library keeps its concrete plan; the cohort field is the projection.
Source: 06-additive.tex:11–15,410–430; 10-terminal.tex:76–80,316–330;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.BoxKernels

private theorem add_low_library
    (source : ∀ {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K},
      RetestablePrimitiveLibrary model → Prop) (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D)
    (hlib : ∀ S : AdditiveASpec, ∃ (L : AdditiveALateralLinearization S)
      (A' : AdditiveASlowCoefficientLibrary L) (P' : AdditiveACommonPrimitives A')
      (B : AdditiveALibrarySize P'),
      κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤ B.amplitude ∧
      κ (additiveARoomData S) * S.parameterRadius ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
        ∃ library : RetestablePrimitiveLibrary (.additiveA S C),
          source library)
    (S : AdditiveASpec) :
    ∃ thr₀ : ℝ, 1 < thr₀ ∧ ∀ thr (h1 : 1 < thr), thr₀ ≤ thr →
      ∃ L : RetestablePrimitiveLibrary
        (.additiveA S (AddRoom.ofLow S κ hκ thr h1).certificate),
        source L := by
  obtain ⟨L, A', P', B, hBa, hBp, hB⟩ := hlib S
  refine ⟨max 2 B.threshold, by have := le_max_left 2 B.threshold; linarith, fun thr h1 hthr => ?_⟩
  refine hB _ _ _ ⟨(le_max_right _ _).trans hthr, ?_, ?_⟩
  · show addLowFrac κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤
      B.amplitude
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_) hBa
    exact (lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive).le
  · exact (min_le_left _ _).trans hBp

theorem add_low_library_with_concretePlanSources (κ : AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D)
    (hlib : ∀ S : AdditiveASpec, ∃ (L : AdditiveALateralLinearization S)
      (A' : AdditiveASlowCoefficientLibrary L) (P' : AdditiveACommonPrimitives A')
      (B : AdditiveALibrarySize P'),
      κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤ B.amplitude ∧
      κ (additiveARoomData S) * S.parameterRadius ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
        ∃ library : RetestablePrimitiveLibrary (.additiveA S C),
          PrimitiveLibraryConcretePlanSources library)
    (S : AdditiveASpec) :
    ∃ thr₀ : ℝ, 1 < thr₀ ∧ ∀ thr (h1 : 1 < thr), thr₀ ≤ thr →
      ∃ L : RetestablePrimitiveLibrary
        (.additiveA S (AddRoom.ofLow S κ hκ thr h1).certificate),
        PrimitiveLibraryConcretePlanSources L :=
  add_low_library (fun L => PrimitiveLibraryConcretePlanSources L) κ hκ hlib S

theorem additiveA_middle_source_with_forwardPlanSources (S : AdditiveASpec) :
    ∃ Q : AdditiveAMiddleSource S, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨κ, hκ, hfam⟩ := additive_a_library_family_explicit_with_forwardPlanSources
  obtain ⟨θ, hθ, hsource⟩ := add_low_library (fun L => PrimitiveLibraryForwardPlanSources L) κ hκ hfam S
  obtain ⟨L, hL⟩ := hsource θ hθ le_rfl
  exact ⟨⟨AddRoom.ofLow S κ hκ θ hθ, L, hL.concretePlans.cohortSources⟩, hL⟩

theorem additiveA_middle_source_with_concretePlanSources (S : AdditiveASpec) :
    ∃ Q : AdditiveAMiddleSource S, PrimitiveLibraryConcretePlanSources Q.library :=
  (additiveA_middle_source_with_forwardPlanSources S).imp fun _ h => h.concretePlans

#print axioms additiveA_middle_source_with_forwardPlanSources

end Hilbert16.RawPackets
