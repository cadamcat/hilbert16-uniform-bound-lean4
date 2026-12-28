import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels
/-! # The nonlinear part of the fiber change is quadratic -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `L.converges` gives `HasSum (fun m => t m * u ^ m) (T u)`; split off the
first two terms (`HasSum` of the shifted series, `hasSum_nat_add_iff' 2`), which are
`graph` and `u` (`L.zero_coefficient`, `L.linear_coefficient`). The tail has norm at most
`∑ majorant (m+2) ‖u‖ ^ (m+2)` (`L.majorizes`, summable by comparison with
`L.majorant_summable` since `‖u‖ < stateRadius`), and
`‖u‖ ^ (m+2) ≤ (‖u‖ / r) ^ 2 * r ^ (m+2)` (`r = L.stateRadius`), so the tail is at most
`(‖u‖ / r) ^ 2 * (r / 4)` by `L.majorant_small`, i.e. `‖u‖ ^ 2 / (4 r)`. -/
/-- The fiber change differs from `graph + u` by at most `|u|² / (4 r)`. -/
theorem transform_quadratic {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u : ℂ} (hu : ‖u‖ < L.stateRadius) :
    ‖L.transform upper q R x u - L.graph upper q R x - u‖ ≤ ‖u‖ ^ 2 / (4 * L.stateRadius) := by
  let c : ℕ → ℂ := fun m => L.coefficient upper q R x m
  let f : ℕ → ℂ := fun m => c m * u ^ m
  have hseries : HasSum f (L.transform upper q R x u) := by
    simpa only [f, c] using L.converges upper q R x u hq hR hx hu
  have htail : HasSum (fun m => f (m + 2))
      (L.transform upper q R x u - (L.graph upper q R x + u)) := by
    simpa [f, c, Finset.sum_range_succ, L.zero_coefficient,
      L.linear_coefficient] using (hasSum_nat_add_iff' 2).mpr hseries
  have hr : 0 < L.stateRadius := L.stateRadius_positive
  have hmajorant_u : Summable (fun m =>
      L.majorant (m + 2) * ‖u‖ ^ (m + 2)) := by
    apply L.majorant_summable.of_nonneg_of_le
    · intro m
      exact mul_nonneg (L.majorant_nonnegative _) (pow_nonneg (norm_nonneg _) _)
    · intro m
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu.le _) (L.majorant_nonnegative _)
  have hterm_bound : ∀ m, ‖f (m + 2)‖ ≤
      L.majorant (m + 2) * ‖u‖ ^ (m + 2) := by
    intro m
    dsimp [f, c]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (L.majorizes upper q R x (m + 2) hq hR hx (by omega))
      (pow_nonneg (norm_nonneg _) _)
  have htail_norm_summable : Summable (fun m => ‖f (m + 2)‖) :=
    hmajorant_u.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => hterm_bound m)
  have htail_norm : ‖L.transform upper q R x u - L.graph upper q R x - u‖ ≤
      ∑' m, ‖f (m + 2)‖ := by
    calc
      ‖L.transform upper q R x u - L.graph upper q R x - u‖ =
          ‖L.transform upper q R x u - (L.graph upper q R x + u)‖ := by congr 1; ring
      _ = ‖∑' m, f (m + 2)‖ := by rw [← htail.tsum_eq]
      _ ≤ ∑' m, ‖f (m + 2)‖ := norm_tsum_le_tsum_norm htail_norm_summable
  let α : ℝ := (‖u‖ / L.stateRadius) ^ 2
  have hscaled_power : ∀ m, ‖u‖ ^ (m + 2) ≤ α * L.stateRadius ^ (m + 2) := by
    intro m
    dsimp [α]
    calc
      ‖u‖ ^ (m + 2) = ‖u‖ ^ m * ‖u‖ ^ 2 := by rw [pow_add]
      _ ≤ L.stateRadius ^ m * ‖u‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hu.le _) (sq_nonneg _)
      _ = (‖u‖ / L.stateRadius) ^ 2 * L.stateRadius ^ (m + 2) := by
        rw [div_pow]
        field_simp [ne_of_gt hr]
        ring
  have hmajorant_scaled : ∀ m,
      L.majorant (m + 2) * ‖u‖ ^ (m + 2) ≤
        α * (L.majorant (m + 2) * L.stateRadius ^ (m + 2)) := by
    intro m
    calc
      L.majorant (m + 2) * ‖u‖ ^ (m + 2) ≤
          L.majorant (m + 2) * (α * L.stateRadius ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left (hscaled_power m) (L.majorant_nonnegative _)
      _ = α * (L.majorant (m + 2) * L.stateRadius ^ (m + 2)) := by ring
  have hscaled_sum :
      (∑' m, L.majorant (m + 2) * ‖u‖ ^ (m + 2)) ≤ α * (L.stateRadius / 4) := by
    calc
      (∑' m, L.majorant (m + 2) * ‖u‖ ^ (m + 2)) ≤
          ∑' m, α * (L.majorant (m + 2) * L.stateRadius ^ (m + 2)) :=
        hmajorant_u.tsum_le_tsum hmajorant_scaled
          (L.majorant_summable.mul_left α)
      _ = α * ∑' m, L.majorant (m + 2) * L.stateRadius ^ (m + 2) := by
        rw [tsum_mul_left]
      _ ≤ α * (L.stateRadius / 4) :=
        mul_le_mul_of_nonneg_left L.majorant_small (sq_nonneg _)
  have hfinal : α * (L.stateRadius / 4) = ‖u‖ ^ 2 / (4 * L.stateRadius) := by
    dsimp [α]
    field_simp [ne_of_gt hr]
  calc
    ‖L.transform upper q R x u - L.graph upper q R x - u‖ ≤
        ∑' m, ‖f (m + 2)‖ := htail_norm
    _ ≤ ∑' m, L.majorant (m + 2) * ‖u‖ ^ (m + 2) :=
      htail_norm_summable.tsum_le_tsum hterm_bound hmajorant_u
    _ ≤ α * (L.stateRadius / 4) := hscaled_sum
    _ = ‖u‖ ^ 2 / (4 * L.stateRadius) := hfinal

end Hilbert16.AdditiveA
