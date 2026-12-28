import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.Estimates
/-!
# The path-estimate package

Taylor control of order `N + 2` on the controlled variations gives uniform
real and angular estimates of order `N`.
Source: 02-flags.tex:366–407,409–553,793–835.
-/

namespace Hilbert16.Blueprint.Packages

theorem flag_path_estimates_proof {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) {B : ℝ} (_hB : 0 ≤ B)
    (X : ExplicitFlagPaths A B) (N : ℕ) :
    ∃ J : ℕ, N + 2 ≤ J ∧ ∀ V : ControlledPathVariations X J,
      Nonempty (UniformPathEstimates V N) :=
  ⟨N + 2, le_rfl, fun _ => Hilbert16.FlagPaths.uniform_estimates (S := N + 2) hA (by omega)
    (by omega) le_rfl (by omega)⟩

#print axioms Hilbert16.Blueprint.Packages.flag_path_estimates_proof

end Hilbert16.Blueprint.Packages
