import Hilbert16.Blueprint.FlagGeometry
/-!
# Uniform boundedness of convergent flag backgrounds

A convergent real sequence is bounded: eventual closeness to the limit
plus a finite initial segment maximum. This supplies the uniform
constant for background controls along flag paths.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Convergent flag backgrounds are uniformly bounded per coordinate.
Sketch: project convergence to the coordinate (continuous projection
composed with the convergence), take `N` with distance `< 1` beyond,
and max over the finite head plus limit-plus-one. -/
theorem flagBackgroundBounded {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (l : Fin m) :
    ∃ M : ℝ, ∀ q : ℕ, ‖((A.background q l : ℝ) : ℂ)‖ ≤ M := by
  open Filter Topology Metric in
  have h1 : Tendsto (fun q => A.background q l) atTop (𝓝 (A.backgroundLimit l)) :=
    tendsto_pi_nhds.mp A.background_converges l
  have h2 : Tendsto (fun q => ((A.background q l : ℝ) : ℂ)) atTop
      (𝓝 ((A.backgroundLimit l : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (A.backgroundLimit l)).comp h1
  have h3 : Bornology.IsBounded (Set.range fun q => ((A.background q l : ℝ) : ℂ)) :=
    isBounded_range_of_tendsto _ h2
  rcases h3.exists_norm_le with ⟨M, hM⟩
  exact ⟨M, fun q => hM _ (Set.mem_range_self q)⟩

end Hilbert16.ExponentialMonomial

