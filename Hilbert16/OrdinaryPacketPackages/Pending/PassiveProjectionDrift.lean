import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of the old coordinates of an extended ordinary vector -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/- Proof sketch. `passiveOrdinaryProjection n q` is the coordinate selector of `Fin.castAdd q`
(over `ℂ` and over `ℝ` alike), so the difference on the left has the coordinates `Fin.castAdd q j`
of the difference `v - fun l => (w l : ℂ)` (`coordinateSelector` applied pointwise, `simp`). Its sup
norm is at most that of the full difference (`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`).
source: 04-calculus.tex:49–52,1089–1144 (the old coordinates of a passive extension).
constants: factor 1. -/
/-- Keeping only the old ordinary coordinates of an extended vector and of a real reference does
not increase their distance.
Source: 04-calculus.tex:49–52,1089–1144. -/
theorem passiveOrdinaryProjection_drift_le {n q : ℕ} (v : ComplexSpace (n + q))
    (w : Space (n + q)) :
    ‖passiveOrdinaryProjection (𝕜 := ℂ) n q v -
        fun l => (passiveOrdinaryProjection (𝕜 := ℝ) n q w l : ℂ)‖ ≤
      ‖v - fun l => (w l : ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have hj : (passiveOrdinaryProjection (𝕜 := ℂ) n q v -
        fun l => (passiveOrdinaryProjection (𝕜 := ℝ) n q w l : ℂ)) j
      = (v - fun l => (w l : ℂ)) (Fin.castAdd q j) := by
    simp [passiveOrdinaryProjection, coordinateSelector_apply]
  rw [hj]
  apply norm_le_pi_norm

end Hilbert16.OrdinaryPacketPackages
