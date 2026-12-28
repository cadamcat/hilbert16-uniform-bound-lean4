import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.LayoutRecordDerivative
/-! # The exogenous columns of a compared inverse

The full inverse of the lifted square already has a fixed power
bound. At fixed physical output, its projected tangent differs
from the lower inverse tangent by the small differentiated replay
error multiplied by the two inverse norms. This controls every
exogenous column, including the implicit thickness feedback.
Source: `05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {n m e r : ℕ}

/-- Compare the two actual inverse-record derivatives using their
forward square and record comparisons at the same independent
point. The forward comparison may have a small error, paid by the
two inverse norms. -/
theorem inverse_record_comparison
    (F : Space n →L[ℝ] Space n) (G : Space m →L[ℝ] Space m)
    (Q : Space n →L[ℝ] Space r) (P : Space m →L[ℝ] Space r)
    (drop : Space n →L[ℝ] Space m) (ι : Space e →L[ℝ] Space n) (κ : Space e →L[ℝ] Space m)
    (invF : F.IsInvertible) (invG : G.IsInvertible) (commute : ∀ v, drop (ι v) = κ v)
    (incl : ‖ι‖ ≤ 1) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (square : ∀ v, ‖G (drop v) - drop (F v)‖ ≤ δ * ‖v‖)
    (records : ∀ v, ‖Q v - P (drop v)‖ ≤ δ * ‖v‖)
    (lower : ‖P ∘L (G.inverse ∘L κ)‖ ≤ ε) :
    ‖Q ∘L (F.inverse ∘L ι)‖ ≤ ε + δ * (1 + ‖P‖ * ‖G.inverse‖) * ‖F.inverse‖ := by
  have positive : 0 ≤ ε + δ * (1 + ‖P‖ * ‖G.inverse‖) * ‖F.inverse‖ := by positivity
  refine opNorm_le_bound _ positive fun h => ?_
  let v := F.inverse (ι h)
  let u := G.inverse (κ h)
  have Hv : F v = ι h := invF.self_apply_inverse _
  have Hu : G u = κ h := invG.self_apply_inverse _
  have scale : ‖v‖ ≤ ‖F.inverse‖ * ‖h‖ :=
    (F.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ι.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg _) incl)) (norm_nonneg _))
  have err : ‖G (drop v-u)‖ ≤ δ * ‖v‖ := by
    rw [map_sub,Hu,← commute h,← Hv]
    exact square v
  have near : ‖drop v-u‖ ≤ ‖G.inverse‖ * (δ * ‖v‖) := by
    have bound := G.inverse.le_opNorm (G (drop v-u))
    rw [invG.inverse_apply_self] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left err (norm_nonneg _))
  have old : ‖P u‖ ≤ ε * ‖h‖ :=
    ((P ∘L (G.inverse ∘L κ)).le_opNorm h).trans (mul_le_mul_of_nonneg_right lower (norm_nonneg _))
  change ‖Q v‖ ≤ _
  calc
    ‖Q v‖ = ‖P u + (P (drop v-u) + (Q v - P (drop v)))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖P u‖ + (‖P (drop v-u)‖ + ‖Q v - P (drop v)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ε * ‖h‖ + (‖P‖ * (‖G.inverse‖ * (δ * ‖v‖)) + δ * ‖v‖) :=
      add_le_add old (add_le_add ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left near (norm_nonneg _))) (records v))
    _ = ε * ‖h‖ + δ * (1 + ‖P‖ * ‖G.inverse‖) * ‖v‖ := by ring
    _ ≤ ε * ‖h‖ + δ * (1 + ‖P‖ * ‖G.inverse‖) * (‖F.inverse‖ * ‖h‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left scale (mul_nonneg hδ (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
    _ = _ := by ring

#print axioms inverse_record_comparison

end Hilbert16.CleanRoom
