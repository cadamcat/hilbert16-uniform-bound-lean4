import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.FieldSchwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Field estimates on the lateral parameter domain -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. (1) `‖lateralSlowProfiles … x‖ < min S.profileRadius (1/4)` by
`L.profile_room`; a coordinate is at most the sup norm (`norm_le_pi_norm`). (2) The field
arguments are `Fin.append (Fin.append X (fun _ => v)) η` with `X` the first
`S.slow.count` profiles (`‖X‖ ≤ ‖profiles‖ < S.profileRadius`, via `Fin.castAdd`) and `η` the
ordinary coordinates of `x.2.2` (`‖η - complexify center‖ < L.parameterRadius <
S.parameterRadius`, from the profile box and `L.parameterRadius_small`); apply
`field_profile_estimates` and `‖X‖ / S.profileRadius ≤ 1`. (3) For `‖v‖ < S.stateRadius / 2`,
`additiveAFieldValue … x` is differentiable at `v` (`S.field.analytic` composed with the affine
map `v ↦ arguments`, which lands in `S.field.domain` by `L.field_room`), and Lipschitz with
constant `2 bound / stateRadius` on the ball of radius `stateRadius / 2` (part (2)), which is
a neighborhood of `v`; hence `‖deriv‖ ≤` that constant (e.g. `norm_deriv_le_of_lip'` or
`HasDerivAt.le_of_lip'`). -/
/-- On the lateral parameter domain the diagonal profile is at most `1/4`, and
the field is Lipschitz in the state with constant `2 bound / stateRadius` on
half the state disk, where its state derivative is bounded by the same constant. -/
theorem neighbor_field_estimates {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    ‖lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)‖ ≤ 1 / 4 ∧
    (∀ v v' : ℂ, ‖v‖ ≤ S.stateRadius / 2 → ‖v'‖ ≤ S.stateRadius / 2 →
      ‖additiveAFieldValue L.geometry S upper q R x v -
          additiveAFieldValue L.geometry S upper q R x v'‖ ≤
        2 * S.field.bound / S.stateRadius * ‖v - v'‖) ∧
    ∀ v : ℂ, ‖v‖ < S.stateRadius / 2 →
      ‖additiveAStateSlope L.geometry S upper q R x v‖ ≤ 2 * S.field.bound / S.stateRadius := by
  have hprofile := L.profile_room upper q R x hq hR hx
  have hdiagonal :
      ‖lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)‖ ≤
        1 / 4 := by
    apply (norm_le_pi_norm _ _).trans
    exact (hprofile.trans_le (min_le_right _ _)).le
  let X : ComplexSpace S.slow.count := fun i =>
    lateralSlowProfiles L.geometry S.slow upper q R x (Fin.castAdd 1 i)
  let η : ComplexSpace S.ordinaryDimension := fun i =>
    x.2.2 (Fin.natAdd (S.slow.count + 1) i)
  have hXle : ‖X‖ ≤ ‖lateralSlowProfiles L.geometry S.slow upper q R x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    change ‖lateralSlowProfiles L.geometry S.slow upper q R x (Fin.castAdd 1 i)‖ ≤ _
    exact norm_le_pi_norm (lateralSlowProfiles L.geometry S.slow upper q R x)
      (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius :=
    lt_of_le_of_lt hXle (hprofile.trans_le (min_le_left _ _))
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
    exact hx.2.2.2.trans L.parameterRadius_small
  have hratio : ‖X‖ / S.profileRadius ≤ 1 :=
    div_le_one_of_le₀ hX.le S.profileRadius_positive.le
  have hcoef :
      2 * S.field.bound * ‖X‖ / (S.profileRadius * S.stateRadius) ≤
        2 * S.field.bound / S.stateRadius := by
    calc
      2 * S.field.bound * ‖X‖ / (S.profileRadius * S.stateRadius) =
          (2 * S.field.bound / S.stateRadius) * (‖X‖ / S.profileRadius) := by
            field_simp [ne_of_gt S.profileRadius_positive, ne_of_gt S.stateRadius_positive]
      _ ≤ 2 * S.field.bound / S.stateRadius := by
        apply mul_le_of_le_one_right _ hratio
        exact div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
          S.stateRadius_positive.le
  have hfieldLip : ∀ v v' : ℂ, ‖v‖ ≤ S.stateRadius / 2 →
      ‖v'‖ ≤ S.stateRadius / 2 →
      ‖additiveAFieldValue L.geometry S upper q R x v -
          additiveAFieldValue L.geometry S upper q R x v'‖ ≤
        (2 * S.field.bound / S.stateRadius) * ‖v - v'‖ := by
    intro v v' hv hv'
    have hest := field_profile_estimates S X v v' η hX hv hv' hη
    have hest' :
        ‖additiveAFieldValue L.geometry S upper q R x v -
            additiveAFieldValue L.geometry S upper q R x v'‖ ≤
          (2 * S.field.bound * ‖X‖ / (S.profileRadius * S.stateRadius)) * ‖v - v'‖ := by
      simpa [additiveAFieldValue, additiveAArguments, X, η] using hest.2
    exact hest'.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  refine ⟨hdiagonal, ?_, ?_⟩
  · intro v v' hv hv'
    exact hfieldLip v v' hv hv'
  · intro v hv
    have hε : 0 < S.stateRadius / 2 - ‖v‖ := by linarith
    have hlip : ∀ᶠ w in 𝓝 v,
        ‖additiveAFieldValue L.geometry S upper q R x w -
            additiveAFieldValue L.geometry S upper q R x v‖ ≤
          (2 * S.field.bound / S.stateRadius) * ‖w - v‖ := by
      filter_upwards [Metric.ball_mem_nhds v hε] with w hw
      have hwv : ‖w - v‖ < S.stateRadius / 2 - ‖v‖ := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have hsum : ‖w - v‖ + ‖v‖ < S.stateRadius / 2 := by linarith
      have hw' : ‖w‖ ≤ S.stateRadius / 2 := le_of_lt <| calc
        ‖w‖ = ‖(w - v) + v‖ := by congr 1; abel
        _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
        _ < S.stateRadius / 2 := hsum
      exact hfieldLip w v hw' hv.le
    have hCnonneg : 0 ≤ 2 * S.field.bound / S.stateRadius :=
      div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
        S.stateRadius_positive.le
    have hderiv := norm_deriv_le_of_lip' hCnonneg hlip
    simpa [additiveAStateSlope] using hderiv

end Hilbert16.AdditiveA
