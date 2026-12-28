import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Fixed bounds for contact powers before choosing narrower bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

/-- A fixed finite exponent list has reciprocal power bounds on the
whole contact interval of relative width one. The bound is independent
of the chosen baseline and every later narrower contact bin.
Source: 09-subdivision.tex:130–146. -/
theorem contact_powers_common_bound {N : ℕ} (r : Fin N → ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j y, y ∈ Icc (0 : ℝ) 1 →
      K⁻¹ ≤ Real.rpow (1 + y) (r j) ∧ Real.rpow (1 + y) (r j) ≤ K := by
  let U : Fin N → Space 1 → ℝ := fun j x => Real.rpow (1 + (1 + x 0) / 2) (r j)
  have hp (x : Space 1) (hx : x ∈ argumentCube 1) : 0 < 1 + (1 + x 0) / 2 := by
    have h := (abs_le.mp (hx 0)).1
    linarith
  have hc (j : Fin N) : ContinuousOn (U j) (argumentCube 1) := by
    have h : Continuous (fun x : Space 1 => 1 + (1 + x 0) / 2) := by fun_prop
    exact h.continuousOn.rpow_const (fun x hx => Or.inl (ne_of_gt (hp x hx)))
  obtain ⟨K, hK, hb⟩ := positive_units_common_bound U hc
    (fun j x hx => Real.rpow_pos_of_pos (hp x hx) _)
  refine ⟨K, hK, fun j y hy => ?_⟩
  let x : Space 1 := fun _ => 2 * y - 1
  have hx : x ∈ argumentCube 1 := by
    intro k
    apply abs_le.mpr
    dsimp only [x]
    constructor <;> linarith [hy.1, hy.2]
  have heq : 1 + (1 + x 0) / 2 = 1 + y := by dsimp only [x]; ring
  simpa only [U, heq] using hb j x hx

theorem abs_le_mul_abs_of_unit_lower {old new v K : ℝ} (hK : 0 < K)
    (hv : 0 < v) (hlow : K⁻¹ ≤ v) (hrep : old = new * v) : |new| ≤ K * |old| := by
  have hKv : 1 ≤ K * v := by
    have h := mul_le_mul_of_nonneg_left hlow hK.le
    simpa only [mul_inv_cancel₀ (ne_of_gt hK)] using h
  calc
    |new| = |new| * 1 := (mul_one _).symm
    _ ≤ |new| * (K * v) := mul_le_mul_of_nonneg_left hKv (abs_nonneg _)
    _ = K * |old| := by rw [hrep, abs_mul, abs_of_pos hv]; ring

/-- All new mixed profiles remain small up to one constant fixed by
the old clock exponent list, before any contact baselines are chosen.
Source: 09-subdivision.tex:127–146. -/
theorem contactMixedProfiles_bound {a : ℕ} (X : ScalarProfiles a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (baseline : Space a → ℝ) (hs : ∀ j, X.statePower j ≠ 0)
      (p : Space a) (θ : ℝ), 0 < baseline p → 0 < θ → θ / baseline p ≤ 1 →
      ∀ u j, |(contactMixedProfiles X baseline hs).value p θ u j| ≤
        K * |X.value p (baseline p + θ) u j| := by
  obtain ⟨K, hK, hb⟩ := contact_powers_common_bound (fun j => (X.clockPower j : ℝ))
  refine ⟨K, hK, fun baseline hs p θ ht hθ hy u j => ?_⟩
  have hypos : 0 < θ / baseline p := div_pos hθ ht
  exact abs_le_mul_abs_of_unit_lower (zero_lt_one.trans_le hK)
    (Real.rpow_pos_of_pos (by linarith) _) (hb j _ ⟨hypos.le, hy⟩).1
    (contactMixedProfiles_identity X baseline hs p ht hθ u j)

/-- Every old bounded pure-time monomial gives a bounded baseline
coefficient, uniformly for every contact bin of relative width at most
one. Source: 09-subdivision.tex:127–146. -/
theorem contact_baseline_coefficients_bound {N : ℕ} (r : Fin N → ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j (b t θ : ℝ), 0 < t → 0 < θ → θ / t ≤ 1 →
      |b * Real.rpow t (r j)| ≤ K * |b * Real.rpow (t + θ) (r j)| := by
  obtain ⟨K, hK, hb⟩ := contact_powers_common_bound r
  refine ⟨K, hK, fun j b t θ ht hθ hy => ?_⟩
  have hypos : 0 < θ / t := div_pos hθ ht
  have hbase : 0 < 1 + θ / t := by linarith
  have hrep : b * Real.rpow (t + θ) (r j) =
      (b * Real.rpow t (r j)) * Real.rpow (1 + θ / t) (r j) := by
    simp only [Real.rpow_eq_pow]
    rw [contact_clock_factorization ht, Real.mul_rpow ht.le hbase.le, mul_assoc]
  exact abs_le_mul_abs_of_unit_lower (zero_lt_one.trans_le hK)
    (Real.rpow_pos_of_pos hbase _) (hb j _ ⟨hypos.le, hy⟩).1 hrep

#print axioms contact_powers_common_bound
#print axioms contactMixedProfiles_bound
#print axioms contact_baseline_coefficients_bound

end Hilbert16.ScalarSubdivision
