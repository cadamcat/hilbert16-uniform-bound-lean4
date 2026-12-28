import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimates.LogarithmDefect
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The real and vertical estimates and the background defect give the
horizontal phase estimate. Source: 02-flags.tex:352–364,389–407. -/
def estimatesOfBase {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimatesBase P D N width start)
    (hdefect : ∀ sign j l, ∃ c : ℝ, ∀ z, z ∈ angularRange P j width start →
      ‖fderiv ℝ (fun w => (D sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (D sign j).background w l) z Complex.I‖ ≤ c * |z.im|) :
    PathEstimates P D N width start where
  toPathEstimatesBase := H
  horizontal_phase := horizontal_phase_of_logarithm_defect H.error H.constant_positive
    (fun _ _ hz => hz.1) H.determination_domain H.positive
    (fun i u hu => (H.first_bounds i u hu).2)
    (fun sign j z hz => H.vertical_real_speed sign j j z le_rfl hz)
    (fun sign j => logarithm_defect_eventually H.error (fun _ _ hz => hz)
      H.path_domain H.determination_domain H.positive
      (fun i u hu => (H.first_bounds i u hu).1) H.gap_diverges H.angular_real
      hdefect sign j j le_rfl)

/-- Restrict the background defect to any later start. -/
theorem determination_defect {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J : ℕ}
    (V : ControlledPathVariations X J) {q : ℕ} (hq : V.first ≤ q)
    {S : ℝ} (hS : (V.path q).anchor - B ≤ S) :
    ∀ sign j l, ∃ c : ℝ, ∀ z, z ∈ angularRange (V.path q) j V.width S →
      ‖fderiv ℝ (fun w => (V.determination q sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (V.determination q sign j).background w l) z Complex.I‖ ≤
          c * |z.im| :=
  fun sign j l => (V.background_defect q hq sign j l).imp fun _ hc z hz =>
    hc z ⟨lt_of_le_of_lt hS hz.1, hz.2⟩

end Hilbert16.PackageProofs.PathEstimates
