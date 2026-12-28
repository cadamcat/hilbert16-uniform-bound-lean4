import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionTest
/-! # Vertical drift of an ordinary test on the zero section -/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

/- Proof sketch. The new value is `complexOrdinarySection n (T.value z)` and the new real reference
is `ordinaryZeroSection n (T.real_reference u)` (`thickenOrdinaryTest`). Both insert a zero last
coordinate and keep the others, so the difference of the two new vectors has the coordinates of the
old difference and a zero last coordinate (`Fin.lastCases`). Its sup norm is at most the old one
(`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`).
source: 04-calculus.tex:49–52.
constants: factor 1. -/
/-- Inserting a zero ordinary coordinate does not increase the distance of an ordinary value from
its real reference.
Source: 04-calculus.tex:49–52. -/
theorem thickenOrdinaryTest_drift_le {n N : ℕ} (T : OrdinaryTest n (0 : Space n) N) (z : ℂ)
    (u : ℝ) :
    ‖(thickenOrdinaryTest T).value z -
        fun l => ((thickenOrdinaryTest T).real_reference u l : ℂ)‖ ≤
      ‖T.value z - fun l => (T.real_reference u l : ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
  intro l
  refine Fin.lastCases ?_ (fun i => ?_) l
  · have h0 : ((thickenOrdinaryTest T).value z -
        fun j => ((thickenOrdinaryTest T).real_reference u j : ℂ)) (Fin.last n) = 0 := by
      simp [thickenOrdinaryTest, complexOrdinarySection_apply, ordinaryZeroSection_apply]
    rw [h0, norm_zero]
    exact norm_nonneg _
  · have hi : ((thickenOrdinaryTest T).value z -
        fun j => ((thickenOrdinaryTest T).real_reference u j : ℂ)) i.castSucc =
        (T.value z - fun j => (T.real_reference u j : ℂ)) i := by
      simp [thickenOrdinaryTest, complexOrdinarySection_apply, ordinaryZeroSection_apply]
    rw [hi]
    exact norm_le_pi_norm _ i

end Hilbert16.OrdinaryProducers
