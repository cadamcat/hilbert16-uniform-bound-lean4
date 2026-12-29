import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PowerBalls
/-! # Directional derivatives on power balls -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ}

/-- The `n`-th derivative of a directional derivative is controlled by
the `(n+1)`-st derivative. -/
theorem norm_iteratedFDeriv_dir_le {u : Space N → ℝ} {x : Space N} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) (v : Space N) :
    ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) u x‖ := by
  have hd : ContDiffAt ℝ n (fderiv ℝ u) x := hu.fderiv_right (by exact_mod_cast le_rfl)
  let Lv : (Space N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have eq : (fun z => fderiv ℝ u z v) = Lv ∘ fderiv ℝ u := rfl
  have bound : ‖Lv‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
      change ‖L v‖ ≤ ‖v‖ * ‖L‖
      rw [mul_comm]
      exact L.le_opNorm v
  rw [eq, Lv.iteratedFDeriv_comp_left hd le_rfl, ← norm_iteratedFDeriv_fderiv]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

variable {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}

end Hilbert16.CleanRoom
