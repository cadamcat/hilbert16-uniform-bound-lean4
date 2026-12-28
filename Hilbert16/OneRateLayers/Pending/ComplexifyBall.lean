import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Complexification preserves distances
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/- Proof sketch. `dist (complexify t) (complexify s) = dist t s`: both are sup norms over `Fin n`
(`dist_pi_def`/`Pi.dist_def`), and `dist ((t j : ℂ)) ((s j : ℂ)) = dist (t j) (s j)`
(`Complex.dist_ofReal`). Hence membership in the balls agree (`Metric.mem_ball`). -/
private theorem dist_complexify_eq {n : ℕ} (x y : Space n) :
    dist (complexify x) (complexify y) = dist x y := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    dsimp [complexify]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact dist_le_pi_dist x y j
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    have h := dist_le_pi_dist (complexify x) (complexify y) j
    dsimp [complexify] at h
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at h
    exact h

/-- A real point is in a ball of radius `ρ` about `s` iff its complexification is in the complex ball of
radius `ρ` about the complexification of `s`. -/
theorem complexify_mem_ball {n : ℕ} {t s : Space n} {ρ : ℝ} :
    complexify t ∈ Metric.ball (complexify s) ρ ↔ t ∈ Metric.ball s ρ := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_complexify_eq]

end Hilbert16.OneRateLayers
