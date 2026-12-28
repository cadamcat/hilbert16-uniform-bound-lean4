import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Estimates
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- On every selected explicit path whose angular ranges are controlled, each
further fixed order is available sufficiently far towards infinity on that same
path, for controlled variations of sufficient order. The start may depend on the
member; no uniformity over the members is claimed.
Source: 04-calculus.tex:36–39; 03-separation.tex:106–109; 02-flags.tex:286, 366–407. -/
theorem flag_path_estimates_on_path_proof {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) {B : ℝ} (hB : 0 ≤ B)
    (X : ExplicitFlagPaths A B) (N : ℕ) :
    ∃ J : ℕ, N + 2 ≤ J ∧ ∀ (V : ControlledPathVariations X J) (q : ℕ), V.first ≤ q →
      ∃ S : ℝ, (V.path q).anchor - B ≤ S ∧
        Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S) := by
  refine ⟨N + 2, le_rfl, fun V q hq => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + V.first := ⟨q - V.first, by omega⟩
  exact Construction.OnPath.path_estimates
    (V := Construction.OnPath.shiftVariations V)
    (S := N + 2) hA (by omega) (by omega) le_rfl (by omega) d

end Hilbert16.PackageProofs.PathEstimatesOnPath
