import Mathlib.Data.Nat.Cast.Field
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
/-! # A fixed integer charge unit for rational mixed intercepts -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

/-- Positive rational rates become positive integer weights after one
fixed denominator is cleared. The quotient is obtained from divisibility.
Source: 07-regular.tex:24–40; 10-terminal.tex:922–932. -/
theorem positive_rational_integer_charge (r : ℚ) (D : ℕ) (hr : 0 < r)
    (hD : 0 < D) (divides : r.den ∣ D) :
    ∃ w : ℕ, 0 < w ∧ (w : ℝ) = (D : ℝ) * (r : ℝ) := by
  obtain ⟨k, hk⟩ := divides
  have hnum : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr.le)
  have hid : ((r.num.toNat * k : ℕ) : ℚ) = (D : ℚ) * r := by
    rw [hk, Nat.cast_mul, Nat.cast_mul, hnum]
    linear_combination -(k : ℚ) * Rat.mul_den_eq_num r
  have hreal : ((r.num.toNat * k : ℕ) : ℝ) = (D : ℝ) * (r : ℝ) := by
    exact_mod_cast hid
  refine ⟨r.num.toNat * k, ?_, hreal⟩
  have hp : (0 : ℝ) < ((r.num.toNat * k : ℕ) : ℝ) := by
    rw [hreal]
    exact mul_pos (Nat.cast_pos.mpr hD) (Rat.cast_pos.mpr hr)
  exact_mod_cast hp

structure MixedChargeNormalization (S : MixedSpec) where
  scale : ℕ
  scale_positive : 0 < scale
  leftWeight : Fin S.left.count → ℕ
  rightWeight : Fin S.right.count → ℕ
  left_positive : ∀ j, 0 < leftWeight j
  right_positive : ∀ j, 0 < rightWeight j
  left_identity : ∀ j, 0 < S.left.intercept j →
    (leftWeight j : ℝ) = (scale : ℝ) * (S.left.intercept j : ℝ)
  right_identity : ∀ j, 0 < S.right.intercept j →
    (rightWeight j : ℝ) = (scale : ℝ) * (S.right.intercept j : ℝ)

abbrev MixedChargeNormalization.left {S : MixedSpec} (N : MixedChargeNormalization S) : ChargeList :=
  ⟨S.left.count, N.leftWeight, N.left_positive⟩
abbrev MixedChargeNormalization.right {S : MixedSpec} (N : MixedChargeNormalization S) : ChargeList :=
  ⟨S.right.count, N.rightWeight, N.right_positive⟩

/-- Both endpoint lists share one fixed positive integer scale. Slots
whose length intercept is zero receive an arbitrary positive weight; their
actual fast amplitude will be zero.
Source: 07-regular.tex:24–40; 10-terminal.tex:922–932,1085–1105. -/
theorem mixed_charge_normalization_exists (S : MixedSpec) :
    Nonempty (MixedChargeNormalization S) := by
  let D := (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den
  have hD : 0 < D := Nat.mul_pos
    (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)
  have left (j : Fin S.left.count) : ∃ w : ℕ, 0 < w ∧
      (0 < S.left.intercept j → (w : ℝ) = (D : ℝ) * (S.left.intercept j : ℝ)) := by
    by_cases hp : 0 < S.left.intercept j
    · obtain ⟨w, hw, hid⟩ := positive_rational_integer_charge (S.left.intercept j) D hp hD
        (dvd_mul_of_dvd_left
          (Finset.dvd_prod_of_mem (fun i => (S.left.intercept i).den) (Finset.mem_univ j)) _)
      exact ⟨w, hw, fun _ => hid⟩
    · exact ⟨1, one_pos, fun h => (hp h).elim⟩
  have right (j : Fin S.right.count) : ∃ w : ℕ, 0 < w ∧
      (0 < S.right.intercept j → (w : ℝ) = (D : ℝ) * (S.right.intercept j : ℝ)) := by
    by_cases hp : 0 < S.right.intercept j
    · obtain ⟨w, hw, hid⟩ := positive_rational_integer_charge (S.right.intercept j) D hp hD
        (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun i => (S.right.intercept i).den) (Finset.mem_univ j)) _)
      exact ⟨w, hw, fun _ => hid⟩
    · exact ⟨1, one_pos, fun h => (hp h).elim⟩
  choose l hl using left
  choose r hr using right
  exact ⟨⟨D, hD, l, r, fun j => (hl j).1, fun j => (hr j).1,
    fun j => (hl j).2, fun j => (hr j).2⟩⟩

end Hilbert16.RawPackets
