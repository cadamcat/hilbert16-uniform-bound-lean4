import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels
/-! # Size of the lateral fiber change -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/- Proof sketch. `L.converges` writes `T x u = ∑ m, coefficient m * u^m`; the terms `m = 0, 1`
are `graph x` and `u` (`L.zero_coefficient`, `L.linear_coefficient`); split off two terms
(`HasSum.sum_range_add` / `hasSum_nat_add_iff`). The tail has
`‖coefficient (m+2) u^(m+2)‖ ≤ majorant (m+2) stateRadius^(m+2)` (`L.majorizes`,
`‖u‖ < stateRadius`), summable by `L.majorant_summable` with sum `≤ stateRadius / 4`
(`L.majorant_small`); `‖graph x‖ ≤ stateRadius / 16` by `L.graph_small`. -/
/-- The lateral fiber change moves a state of the fiber disk by at most the
graph size and a quarter of the disk. Source: `06-additive.tex:285–294,351–364`. -/
theorem transform_norm_le (L : AdditiveALateralLinearization S) (upper : Bool) {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u : ℂ} (hu : ‖u‖ < L.stateRadius) :
    ‖L.transform upper q R x u‖ ≤ L.stateRadius / 16 + ‖u‖ + L.stateRadius / 4 := by
  let c : ℕ → ℂ := fun m => L.coefficient upper q R x m
  let f : ℕ → ℂ := fun m => c m * u ^ m
  have hseries : HasSum f (L.transform upper q R x u) := by
    simpa only [f, c] using L.converges upper q R x u hq hR hx hu
  have htail : HasSum (fun m => f (m + 2))
      (L.transform upper q R x u - (L.graph upper q R x + u)) := by
    simpa [f, c, Finset.sum_range_succ, L.zero_coefficient,
      L.linear_coefficient] using (hasSum_nat_add_iff' 2).mpr hseries
  have hterm_bound : ∀ m, ‖f (m + 2)‖ ≤
      L.majorant (m + 2) * L.stateRadius ^ (m + 2) := by
    intro m
    calc
      ‖f (m + 2)‖ = ‖c (m + 2)‖ * ‖u‖ ^ (m + 2) := by
        dsimp [f, c]; rw [norm_mul, norm_pow]
      _ ≤ L.majorant (m + 2) * ‖u‖ ^ (m + 2) :=
        mul_le_mul_of_nonneg_right (L.majorizes upper q R x (m + 2) hq hR hx (by omega))
          (pow_nonneg (norm_nonneg _) _)
      _ ≤ L.majorant (m + 2) * L.stateRadius ^ (m + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.le _)
          (L.majorant_nonnegative _)
  have htail_norm_summable : Summable (fun m => ‖f (m + 2)‖) :=
    L.majorant_summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound
  have htail_bound : ‖L.transform upper q R x u - (L.graph upper q R x + u)‖ ≤
      L.stateRadius / 4 := by
    calc
      ‖L.transform upper q R x u - (L.graph upper q R x + u)‖ = ‖∑' m, f (m + 2)‖ := by
        rw [← htail.tsum_eq]
      _ ≤ ∑' m, ‖f (m + 2)‖ := norm_tsum_le_tsum_norm htail_norm_summable
      _ ≤ ∑' m, L.majorant (m + 2) * L.stateRadius ^ (m + 2) :=
        htail_norm_summable.tsum_le_tsum hterm_bound L.majorant_summable
      _ ≤ L.stateRadius / 4 := L.majorant_small
  have hgraph : ‖L.graph upper q R x‖ ≤ L.stateRadius / 16 :=
    L.graph_small upper q R x hq hR hx
  have heq : ‖L.transform upper q R x u‖ =
      ‖(L.graph upper q R x + u) + (L.transform upper q R x u - (L.graph upper q R x + u))‖ := by
    congr 1
    ring
  calc
    ‖L.transform upper q R x u‖ =
        ‖(L.graph upper q R x + u) + (L.transform upper q R x u - (L.graph upper q R x + u))‖ := heq
    _ ≤ ‖L.graph upper q R x + u‖ + ‖L.transform upper q R x u - (L.graph upper q R x + u)‖ :=
      norm_add_le _ _
    _ ≤ (‖L.graph upper q R x‖ + ‖u‖) + ‖L.transform upper q R x u - (L.graph upper q R x + u)‖ := by
      linarith [norm_add_le (L.graph upper q R x) u]
    _ ≤ L.stateRadius / 16 + ‖u‖ + L.stateRadius / 4 := by
      linarith

end Hilbert16.AdditiveA

