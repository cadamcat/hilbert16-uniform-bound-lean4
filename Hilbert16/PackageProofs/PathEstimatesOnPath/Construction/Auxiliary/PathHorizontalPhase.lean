import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary.PathHorizontalOfDefect
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary.PathLogarithmDefect
/-!
# Path estimates with their horizontal phase

The real and vertical path estimates, together with backgrounds whose antiholomorphic
defect vanishes on the real ray, give the horizontal phase bound of the path estimates.
Controlled path variations carry such backgrounds on their angular ranges.
Source: 02-flags.tex:352–364,389–407.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary

open Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The horizontal phase bound from the real and vertical estimates and the background
defects. Source: 02-flags.tex:352–364,389–407. -/
theorem PathEstimatesBase.horizontal_phase_of_defect {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimatesBase P D N width start)
    (hdefect : ∀ sign j l, ∃ c : ℝ, ∀ z, z ∈ angularRange P j width start →
      ‖fderiv ℝ (fun w => (D sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (D sign j).background w l) z Complex.I‖ ≤ c * |z.im|) :
    ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
      |fderiv ℝ (fun w => ((D sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * P.referenceLog j z.re) :=
  PathEstimatesBase.horizontal_phase_of_logarithm_defect H fun sign j =>
    PathEstimatesBase.logarithm_defect_eventually H hdefect sign j j le_rfl

/-- Path estimates from their real and vertical part and the background defects. -/
def PathEstimates.ofBase {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimatesBase P D N width start)
    (hdefect : ∀ sign j l, ∃ c : ℝ, ∀ z, z ∈ angularRange P j width start →
      ‖fderiv ℝ (fun w => (D sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (D sign j).background w l) z Complex.I‖ ≤ c * |z.im|) :
    PathEstimates P D N width start :=
  { toPathEstimatesBase := H
    horizontal_phase := PathEstimatesBase.horizontal_phase_of_defect H hdefect }

/-- The background defects of controlled variations on the angular ranges of any later
start. -/
theorem ControlledPathVariations.determination_defect {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) {q : ℕ}
    (hq : V.first ≤ q) {S : ℝ} (hS : (V.path q).anchor - B ≤ S) :
    ∀ sign j l, ∃ c : ℝ, ∀ z, z ∈ angularRange (V.path q) j V.width S →
      ‖fderiv ℝ (fun w => (V.determination q sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (V.determination q sign j).background w l) z
          Complex.I‖ ≤ c * |z.im| :=
  fun sign j l => (V.background_defect q hq sign j l).imp fun _ hc z hz =>
    hc z ⟨lt_of_le_of_lt hS hz.1, hz.2⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
