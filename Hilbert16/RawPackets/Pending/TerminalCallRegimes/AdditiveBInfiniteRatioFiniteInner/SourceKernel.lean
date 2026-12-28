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
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.AdditiveBExplicitFamilySources
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBBudgetWithSource
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Canonical residual additive kernels with retained library sources

The numerical room and its actual library are constructed from the analytic
specification, before choosing any original action cut or point.
Source: 06-additive.tex:62–103,129–170; 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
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

/-- Every residual analytic specification constructs an actual compatible
kernel and source library on its canonical independent arguments. -/
theorem residualSourceKernel_exists (S : AdditiveBSpec) : Nonempty (ResidualSourceKernel S) := by
  obtain ⟨κ, hκ, hlib⟩ := additive_b_library_family_explicit_with_chartCohortSources
  obtain ⟨budget, thrB, hbudget, hkernel⟩ := exists_additiveB_budget_kernel_with_source
  obtain ⟨T, A, P, B, _, _, _, hB⟩ := hlib S
  let thr := max 2 (max B.threshold (thrB (additiveBRoomData S))) + 1
  let amp := min (budget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius)
    B.amplitude / 2
  let inRad := min (S.stateRadius / 4) B.inputRadius / 2
  let pSlack := min S.parameterRadius B.parameterRadius / 2
  have hthr : max 1 (thrB (additiveBRoomData S)) < thr := by
    have hh : max 1 (thrB (additiveBRoomData S)) ≤
        max 2 (max B.threshold (thrB (additiveBRoomData S))) :=
      max_le_max (by norm_num) (le_max_right _ _)
    dsimp only [thr]
    linarith only [hh]
  have hcore : 0 < budget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius :=
    mul_pos (hbudget _) (lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive)
  have hamp : 0 < amp := half_pos (lt_min hcore B.amplitude_positive)
  have hampcore : amp ≤ budget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius := by
    have hm := min_le_left
      (budget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius) B.amplitude
    dsimp only [amp]
    linarith only [hm, hcore]
  have hampB : amp ≤ B.amplitude := by
    have hm := min_le_right
      (budget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius) B.amplitude
    dsimp only [amp]
    linarith only [hm, B.amplitude_positive]
  have hin : 0 < inRad := half_pos
    (lt_min (div_pos S.stateRadius_positive (by norm_num)) B.inputRadius_positive)
  have hinS : inRad ≤ S.stateRadius / 4 := by
    have hm := min_le_left (S.stateRadius / 4) B.inputRadius
    dsimp only [inRad]
    linarith only [hm, S.stateRadius_positive]
  have hinB : inRad ≤ B.inputRadius := by
    have hm := min_le_right (S.stateRadius / 4) B.inputRadius
    dsimp only [inRad]
    linarith only [hm, B.inputRadius_positive]
  have hp : 0 < pSlack := half_pos (lt_min S.parameterRadius_positive B.parameterRadius_positive)
  have hpS : pSlack < S.parameterRadius := by
    have hm := min_le_left S.parameterRadius B.parameterRadius
    dsimp only [pSlack]
    linarith only [hm, S.parameterRadius_positive]
  have hpB : pSlack ≤ B.parameterRadius := by
    have hm := min_le_right S.parameterRadius B.parameterRadius
    dsimp only [pSlack]
    linarith only [hm, B.parameterRadius_positive]
  obtain ⟨K, C, hL, ht, ha, hi, hp', _, hunique, _, hroom, hsource⟩ :=
    hkernel S thr amp inRad pSlack hthr hamp hampcore hin hinS hp hpS
  have hcompatible : B.Compatible C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht]
      have hh : B.threshold ≤ max 2 (max B.threshold (thrB (additiveBRoomData S))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [thr]
      linarith only [hh]
    · rwa [ha]
    · rwa [hi]
    · rwa [hp']
  obtain ⟨L, hsourceL⟩ := hB _ K C hcompatible
  exact ⟨⟨K, C, hL, hroom, hsource, hunique, L, hsourceL⟩⟩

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
