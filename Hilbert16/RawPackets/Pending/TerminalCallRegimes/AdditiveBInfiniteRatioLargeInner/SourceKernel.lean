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
import Hilbert16.RawPackets.AdditiveBExplicitFamilySources
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBKernelWithSource
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Independent residual kernels with their actual source libraries

The residual field first supplies its library constants. A smaller numerical
room then supplies the actual scalar kernel, flow identities, working room
and the source library of that same certificate, before any clock cuts.
Source: 06-additive.tex:129–170,1160–1169; 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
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

/-- Construct the kernel and its source library from the residual field,
without a compatible-certificate or source-library premise.
Source: 06-additive.tex:129–170,1160–1169; 10-terminal.tex:973–1029. -/
theorem largeInnerResidualSourceKernel_exists (S : AdditiveBSpec) : Nonempty (LargeInnerResidualSourceKernel S) := by
  obtain ⟨κ, hκ, hfamily⟩ := additive_b_library_family_explicit_with_chartCohortSources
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
    htransfer, hderiv, hstate, (additiveB_workingRoom_iff_source C).mpr hsource, L, hL⟩⟩

/-- The admitted primitive uses this same kernel, certificate and library. -/
def LargeInnerResidualSourceKernel.primitive {S : AdditiveBSpec} (Q : LargeInnerResidualSourceKernel S) :
    AdmittedPrimitive (bDim S) :=
  ⟨Q.kernel, .additiveB S Q.certificate, Q.library, Q.stateRoom, Q.workingRoom⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
