import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.CanonicalLibraryConcretePlanSources
import Hilbert16.RawPackets.MixedForwardLibraryAdmissions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Mixed middle libraries with concrete plan sources

The canonical mixed factory already builds the concrete plan. These
records keep that plan on the same library that the cohort field projects.
Source: 08-mixed.tex:54–65,209–1423; 10-terminal.tex:973–1029;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.BoxKernels
  Hilbert16.TerminalAnnuli

theorem mixed_damped_middle_source_with_forwardPlanSources (S : MixedSpec)
    (hdamp : S.damped = true) :
    ∃ Q : MixedDampedMiddleSource S, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨B, hB⟩ := mixed_library_family_with_forwardPlanSources S
  obtain ⟨M, ha, hi, hp⟩ := DampedRoom.exists_le (S.damped_center hdamp) B.amplitude
    (min B.inputRadius (S.stateRadius / 2)) (min B.parameterRadius (S.parameterRadius / 2))
    B.amplitude_positive (lt_min B.input_positive (half_pos S.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self S.stateRadius_positive))
    (lt_min B.parameter_positive (half_pos S.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self S.parameterRadius_positive))
  obtain ⟨L, hL⟩ := hB _ M.kernel (M.certificate hdamp)
    ⟨ha, by change M.inRad ≤ B.inputRadius; rw [hi]; exact min_le_left _ _,
      by change M.pSlack ≤ B.parameterRadius; rw [hp]; exact min_le_left _ _⟩
  exact ⟨⟨hdamp, M, L, hL.forwardCohorts.cohortSources⟩, hL⟩

theorem mixed_undamped_middle_source_with_forwardPlanSources (S : MixedSpec)
    (hdamp : S.damped = false) :
    ∃ Q : MixedUndampedMiddleSource S, PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨B, hB⟩ := mixed_library_family_with_forwardPlanSources S
  obtain ⟨M, ha, hi, hp, _⟩ := MixedRoom.exists_le S B.amplitude
    (min B.inputRadius (S.stateRadius / 2)) (min B.parameterRadius (S.parameterRadius / 2))
    (S.slopeLimit + 2) B.amplitude_positive
    (lt_min B.input_positive (half_pos S.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self S.stateRadius_positive))
    (lt_min B.parameter_positive (half_pos S.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self S.parameterRadius_positive)) (by linarith)
  obtain ⟨L, hL⟩ := hB _ M.kernel (M.certificate hdamp)
    ⟨ha, by change M.inRad ≤ B.inputRadius; rw [hi]; exact min_le_left _ _,
      by change M.pSlack ≤ B.parameterRadius; rw [hp]; exact min_le_left _ _⟩
  exact ⟨⟨hdamp, M, L, hL.forwardCohorts.cohortSources⟩, hL⟩

theorem mixed_damped_middle_source_with_concretePlanSources (S : MixedSpec)
    (hdamp : S.damped = true) :
    ∃ Q : MixedDampedMiddleSource S, PrimitiveLibraryConcretePlanSources Q.library := by
  obtain ⟨Q, source⟩ := mixed_damped_middle_source_with_forwardPlanSources S hdamp
  exact ⟨Q, source.concretePlans⟩

theorem mixed_undamped_middle_source_with_concretePlanSources (S : MixedSpec)
    (hdamp : S.damped = false) :
    ∃ Q : MixedUndampedMiddleSource S, PrimitiveLibraryConcretePlanSources Q.library := by
  obtain ⟨Q, source⟩ := mixed_undamped_middle_source_with_forwardPlanSources S hdamp
  exact ⟨Q, source.concretePlans⟩

#print axioms mixed_damped_middle_source_with_forwardPlanSources
#print axioms mixed_undamped_middle_source_with_forwardPlanSources

end Hilbert16.RawPackets
