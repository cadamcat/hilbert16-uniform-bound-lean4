import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.Pending.FieldSchwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lipschitz bounds of the principal equation in the state -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {S : AdditiveASpec}

/- Proof sketch. `principalArguments S q Q w χ η v = Fin.append (Fin.append X (fun _ => v)) η`
with `X = principalSlowProfiles S q Q w χ`. The difference of the equations is
`sign (1 + δ q / w) (v - v') + (f v - f v') / w`; `‖(S.sign : ℂ)‖ = 1` by
`S.sign_choice`, and `field_profile_estimates` bounds `‖f v - f v'‖`. For the
derivative: on the open ball of radius `S.stateRadius / 2` the map `f` is
differentiable (`S.field.analytic` composed with the affine map, its points in
`S.field.domain` by `S.larger_room`), and the Lipschitz bound of
`field_profile_estimates` on the closed half ball bounds the derivative at interior
points (`norm_deriv_le_of_lipschitzOn` on a neighbourhood). -/
/-- The principal equation is Lipschitz in the state on half the state disk, with
a constant of the order of the slow profiles plus the linear coefficient; the
state derivative of the field is of the order of the profiles there.
Source: `06-additive.tex:28–61,129–170`. -/
theorem principalEquation_lipschitz {q Q δ w : ℂ} {χ : ComplexSpace S.slow.count}
    {η : ComplexSpace S.ordinaryDimension} (hw : w ≠ 0)
    (hX : ‖principalSlowProfiles S q Q w χ‖ < S.profileRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    (∀ v v' : ℂ, ‖v‖ ≤ S.stateRadius / 2 → ‖v'‖ ≤ S.stateRadius / 2 →
      ‖principalEquation S q Q δ χ η w v - principalEquation S q Q δ χ η w v'‖ ≤
        (‖1 + δ * q / w‖ + 2 * S.field.bound * ‖principalSlowProfiles S q Q w χ‖ /
          (S.profileRadius * S.stateRadius) / ‖w‖) * ‖v - v'‖) ∧
    ∀ v : ℂ, ‖v‖ < S.stateRadius / 2 →
      ‖deriv (fun u => S.field.value (principalArguments S q Q w χ η u)) v‖ ≤
        2 * S.field.bound * ‖principalSlowProfiles S q Q w χ‖ /
          (S.profileRadius * S.stateRadius) := by
  let X := principalSlowProfiles S q Q w χ
  let f : ℂ → ℂ := fun u => S.field.value (principalArguments S q Q w χ η u)
  let C : ℝ := 2 * S.field.bound * ‖X‖ / (S.profileRadius * S.stateRadius)
  have hsignNorm : ‖(S.sign : ℂ)‖ = 1 := by
    rcases S.sign_choice with h | h <;> simp [h]
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) (norm_nonneg X))
      (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
  refine ⟨?_, ?_⟩
  · intro v v' hv hv'
    have hfield : ‖f v - f v'‖ ≤ C * ‖v - v'‖ := by
      simpa [f, X, principalArguments, C] using
        (field_profile_estimates S X v v' η hX hv hv' hη).2
    have heq : principalEquation S q Q δ χ η w v -
        principalEquation S q Q δ χ η w v' =
        (S.sign : ℂ) * (1 + δ * q / w) * (v - v') + (f v - f v') / w := by
      dsimp [principalEquation, f]
      ring
    have hlinear : ‖(S.sign : ℂ) * (1 + δ * q / w) * (v - v')‖ =
        ‖1 + δ * q / w‖ * ‖v - v'‖ := by
      calc
        _ = ‖(S.sign : ℂ)‖ * ‖1 + δ * q / w‖ * ‖v - v'‖ := by
          simp only [norm_mul]
        _ = _ := by rw [hsignNorm]; ring
    calc
      ‖principalEquation S q Q δ χ η w v -
          principalEquation S q Q δ χ η w v'‖ =
          ‖(S.sign : ℂ) * (1 + δ * q / w) * (v - v') + (f v - f v') / w‖ := by
            rw [heq]
      _ ≤ ‖(S.sign : ℂ) * (1 + δ * q / w) * (v - v')‖ +
          ‖(f v - f v') / w‖ := norm_add_le _ _
      _ = ‖1 + δ * q / w‖ * ‖v - v'‖ + ‖f v - f v'‖ / ‖w‖ := by
        rw [hlinear, norm_div]
      _ ≤ ‖1 + δ * q / w‖ * ‖v - v'‖ +
          (C * ‖v - v'‖) / ‖w‖ := by
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_right hfield (norm_nonneg w))
      _ = (‖1 + δ * q / w‖ +
          2 * S.field.bound * ‖principalSlowProfiles S q Q w χ‖ /
            (S.profileRadius * S.stateRadius) / ‖w‖) * ‖v - v'‖ := by
            simp only [C, X]
            ring
  · intro v hv
    have hε : 0 < S.stateRadius / 2 - ‖v‖ := by linarith
    have hlip : ∀ᶠ u in 𝓝 v, ‖f u - f v‖ ≤ C * ‖u - v‖ := by
      filter_upwards [Metric.ball_mem_nhds v hε] with u hu
      have huDist : ‖u - v‖ < S.stateRadius / 2 - ‖v‖ := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hu
      have huNorm : ‖u‖ ≤ S.stateRadius / 2 := by
        calc
          ‖u‖ = ‖(u - v) + v‖ := by congr 1; abel
          _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 2 := le_of_lt (by linarith)
      simpa [f, X, principalArguments, C] using
        (field_profile_estimates S X u v η hX huNorm hv.le hη).2
    have hderiv := norm_deriv_le_of_lip' hCnonneg hlip
    simpa [f] using hderiv

end Hilbert16.AdditiveA
