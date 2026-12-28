import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleRow
import Hilbert16.CleanRoom.RetainedCoordinates
/-! # The transverse column of a one-coordinate replacement -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open ContinuousLinearMap Hilbert16.Blueprint

/-- Eliminate the unknown derivative from the linearized scalar
equation. All physical entries other than the last are fixed in the
fresh direction. The bound also applies when that direction is free.
Source: `05-elimination.tex:103–135,710–729`. -/
theorem scheduled_transverse_column {N M : ℕ} (p : Fin N → Fin M) (z : Fin N)
    (ξ : Fin M) (v : Space M)
    (column : ∀ i, i ≠ p z → v i = (Pi.single ξ (1:ℝ) : Space M) i)
    (fresh : p z ≠ ξ) (L : Space M →L[ℝ] ℝ)
    (eq : L v = 0) {K c w : ℝ} (pos : 0 < K) (bound : ‖L‖ ≤ K)
    (direct : c * w ≤ |L (Pi.single ξ 1)|) :
    c / K * w ≤ |v (p z)| := by
  let e : Space M := Pi.single ξ 1
  have delta : v - e = v (p z) • (Pi.single (p z) 1 : Space M) := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = p z
    · subst j
      rw [Pi.single_eq_same, mul_one, show e (p z) = 0 from Pi.single_eq_of_ne fresh _, sub_zero]
    rw [Pi.single_eq_of_ne h, mul_zero, sub_eq_zero]
    exact column _ h
  have slope := L.le_of_opNorm_le bound (v-e)
  rw [map_sub, eq, zero_sub, norm_neg, Real.norm_eq_abs, delta, norm_smul, Pi.norm_single,
    norm_one, mul_one, Real.norm_eq_abs] at slope
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm _ K]
  exact direct.trans slope

/-- Both the inverse and the changed row use bounds for the
actual normalized square on the same input neighborhood.
Source: `05-elimination.tex:103–135,184–218,710–729`. -/
theorem scheduled_replacement_inverse {N M : ℕ} (p : Fin N → Fin M) (z : Fin N)
    (ξ : Fin M) (fresh : p z ≠ ξ)
    (F : Space N →L[ℝ] Space M)
    (keep : ∀ v i, i ≠ z → F v (p i) = v i)
    (column : ∀ i, i ≠ p z → F (Pi.single z 1) i = (Pi.single ξ (1:ℝ) : Space M) i)
    (L : Space M →L[ℝ] ℝ) (eq : L (F (Pi.single z 1)) = 0)
    {K c w : ℝ} (pos : 0 < K) (bound : ‖L‖ ≤ K)
    (direct : c * w ≤ |L (Pi.single ξ 1)|) (hc : 0 < c) (hw : 0 < w) (unit : w ≤ 1) :
    let A := coordinateSelector (𝕜 := ℝ) p ∘L F
    A.IsInvertible ∧ ‖A.inverse‖ ≤ (1 + (c/K)⁻¹ * (1 + ‖A‖)) * w⁻¹ := by
  intro A
  exact scheduled_one_row_inverse A z keep (div_pos hc pos) hw unit
    (scheduled_transverse_column p z ξ _ column fresh L eq pos bound direct)

#print axioms scheduled_transverse_column
#print axioms scheduled_replacement_inverse

end Hilbert16.CleanRoom.Route
