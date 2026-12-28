import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.OnPath.Estimates
import Hilbert16.OneRateLayers.PathSupply.OnPath.Shift
/-!
# Path estimates far out on each selected path

Taylor control of order `N + 2` on the controlled variations gives, on every
individual selected path whose angular ranges are controlled, the real and
angular estimates of order `N` sufficiently far towards infinity on that same
path. Source: 04-calculus.tex:36–39; 03-separation.tex:106–109; 02-flags.tex:366–407.
-/

namespace Hilbert16.Blueprint.Packages

theorem flag_path_estimates_on_path_proof {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) {B : ℝ} (_hB : 0 ≤ B)
    (X : ExplicitFlagPaths A B) (N : ℕ) :
    ∃ J : ℕ, N + 2 ≤ J ∧ ∀ (V : ControlledPathVariations X J) (q : ℕ), V.first ≤ q →
      ∃ S : ℝ, (V.path q).anchor - B ≤ S ∧
        Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S) := by
  refine ⟨N + 2, le_rfl, fun V q hq => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + V.first := ⟨q - V.first, by omega⟩
  exact Hilbert16.OneRateLayers.PathSupply.OnPath.path_estimates
    (V := Hilbert16.OneRateLayers.PathSupply.OnPath.shiftVariations V)
    (S := N + 2) hA (by omega) (by omega) le_rfl (by omega) d

end Hilbert16.Blueprint.Packages
