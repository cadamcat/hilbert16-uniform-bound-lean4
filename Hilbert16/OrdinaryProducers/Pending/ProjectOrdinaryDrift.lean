import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionFamily
/-! # Vertical drift of a projected ordinary test -/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

/- Proof sketch. The new value is `complexOrdinaryProjection n (T.value z)` and the new real
reference is `fun j => T.real_reference u j.castSucc` (`projectOrdinaryTest`). The difference of
the two new vectors has the coordinates `j.castSucc` of the old difference
(`complexOrdinaryProjection_apply`), so its sup norm is at most the old one
(`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`).
source: 04-calculus.tex:49–52.
constants: factor 1. -/
/-- Dropping the last ordinary coordinate does not increase the distance of an ordinary value from
its real reference.
Source: 04-calculus.tex:49–52. -/
theorem projectOrdinaryTest_drift_le {n N : ℕ} (T : OrdinaryTest (n + 1) (0 : Space (n + 1)) N)
    (z : ℂ) (u : ℝ) :
    ‖(projectOrdinaryTest T).value z -
        fun l => ((projectOrdinaryTest T).real_reference u l : ℂ)‖ ≤
      ‖T.value z - fun l => (T.real_reference u l : ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (norm_nonneg (T.value z - fun l => (T.real_reference u l : ℂ)))).2 fun j => ?_
  have hj : ((projectOrdinaryTest T).value z -
        fun l => ((projectOrdinaryTest T).real_reference u l : ℂ)) j =
      (T.value z - fun l => (T.real_reference u l : ℂ)) j.castSucc := rfl
  rw [hj]
  exact norm_le_pi_norm (T.value z - fun l => (T.real_reference u l : ℂ)) j.castSucc

end Hilbert16.OrdinaryProducers
