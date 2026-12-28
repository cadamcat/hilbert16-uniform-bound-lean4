import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.AdditiveBExplicitFamilyConcretePlanSources
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBKernelWithSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # A concrete plan on the large inner residual kernel

The residual field chooses the same numerical kernel as before. The
library now keeps the concrete plan, and the kernel stores only that
plan's cohort projection.
Source: 06-additive.tex:129–170,1160–1169; 10-terminal.tex:973–1029;
11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PowerAnnuli
open scoped Topology

theorem largeInnerResidualSourceKernel_with_forwardPlan (S : AdditiveBSpec) :
    ∃ Q : LargeInnerResidualSourceKernel S,
      PrimitiveLibraryForwardPlanSources Q.library := by
  obtain ⟨κ, hκ, hfamily⟩ :=
    Hilbert16.RawPackets.additive_b_library_family_explicit_with_forwardPlanSources
  obtain ⟨T, A, P, B, -, -, -, hlib⟩ := hfamily S
  let θ := max (max 1 (addBThr (additiveBRoomData S))) B.threshold + 1
  let b := addBBudget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius
  have hb : 0 < b := mul_pos (addBBudget_pos _) (lt_min (lt_min zero_lt_one
    S.profileRadius_positive) S.stateRadius_positive)
  let amp := min B.amplitude b / 2
  let i := min B.inputRadius (S.stateRadius / 4) / 2
  let p := min B.parameterRadius S.parameterRadius / 2
  have ha : 0 < amp := half_pos (lt_min B.amplitude_positive hb)
  have hi : 0 < i := half_pos (lt_min B.inputRadius_positive
    (div_pos S.stateRadius_positive (by norm_num)))
  have hp : 0 < p := half_pos (lt_min B.parameterRadius_positive S.parameterRadius_positive)
  have ham : amp ≤ b := by
    have hh := min_le_right B.amplitude b
    dsimp only [amp]
    linarith only [hh, hb]
  have haB : amp ≤ B.amplitude := by
    have hh := min_le_left B.amplitude b
    dsimp only [amp]
    linarith only [hh, B.amplitude_positive]
  have hiS : i ≤ S.stateRadius / 4 := by
    have hh := min_le_right B.inputRadius (S.stateRadius / 4)
    dsimp only [i]
    linarith only [hh, S.stateRadius_positive]
  have hiB : i ≤ B.inputRadius := by
    have hh := min_le_left B.inputRadius (S.stateRadius / 4)
    dsimp only [i]
    linarith only [hh, B.inputRadius_positive]
  have hpS : p < S.parameterRadius := by
    have hh := min_le_right B.parameterRadius S.parameterRadius
    dsimp only [p]
    linarith only [hh, S.parameterRadius_positive]
  have hpB : p ≤ B.parameterRadius := by
    have hh := min_le_left B.parameterRadius S.parameterRadius
    dsimp only [p]
    linarith only [hh, B.parameterRadius_positive]
  have hθ : max 1 (addBThr (additiveBRoomData S)) < θ := by
    have hh := le_max_left (max 1 (addBThr (additiveBRoomData S))) B.threshold
    dsimp only [θ]
    linarith only [hh]
  have hθB : B.threshold ≤ θ := by
    have hh := le_max_right (max 1 (addBThr (additiveBRoomData S))) B.threshold
    dsimp only [θ]
    linarith only [hh]
  let M : AddBRoom S := ⟨θ, amp, i, p, hθ, ha, ham, hi, hiS, hp, hpS⟩
  obtain ⟨K, C, hlayout, hthreshold, hamplitude, hinput, hparameter, hdomain,
      htransfer, hderiv, hstate, hsource⟩ := exists_additiveB_kernel_with_source M
  have hcompatible : B.Compatible C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hthreshold]; exact hθB
    · rw [hamplitude]; exact haB
    · rw [hinput]; exact hiB
    · rw [hparameter]; exact hpB
  obtain ⟨L, hL⟩ := hlib _ K C hcompatible
  exact ⟨⟨M, K, C, hlayout, hthreshold, hamplitude, hinput, hparameter, hdomain,
    htransfer, hderiv, hstate, (additiveB_workingRoom_iff_source C).mpr hsource, L,
    hL.concretePlans.cohortSources⟩, hL⟩

theorem largeInnerResidualSourceKernel_with_concretePlan (S : AdditiveBSpec) :
    ∃ Q : LargeInnerResidualSourceKernel S,
      PrimitiveLibraryConcretePlanSources Q.library :=
  (largeInnerResidualSourceKernel_with_forwardPlan S).imp fun _ h => h.concretePlans

#print axioms largeInnerResidualSourceKernel_with_forwardPlan

end Hilbert16.RawPackets.AdditiveBActionNormalization
