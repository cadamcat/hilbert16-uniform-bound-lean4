import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.SchurBlockInverse
/-! # The tangent estimate for a thickness substitution

First control the lower block with the center inverse. Its error
and the error of the records are measured in the full independent
tangent norm. The transverse equation controls the remaining
coordinate. Absorb the comparison error only after this elimination.
Source: `05-elimination.tex:319–352,378–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem inverse_of_lower_bound {N : ℕ} (f : Space N →L[ℝ] Space N) {K : ℝ} (pos : 0 ≤ K)
    (bound : ∀ x, ‖x‖ ≤ K * ‖f x‖) : f.IsInvertible ∧ ‖f.inverse‖ ≤ K := by
  have inj : Function.Injective f.toLinearMap := by
    intro x y he
    have h : f x = f y := he
    have step := bound (x - y)
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at step
    exact sub_eq_zero.mp (norm_le_zero_iff.mp step)
  have surj := LinearMap.injective_iff_surjective.mp inj
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have inv : f.IsInvertible := ⟨e, rfl⟩
  refine ⟨inv, ContinuousLinearMap.opNorm_le_bound _ pos fun y => ?_⟩
  have step := bound (f.inverse y)
  rwa [inv.self_apply_inverse] at step

def thicknessLossConstant (A B C : ℝ) : ℝ := max A (C * (2 + B * A))

theorem thickness_tangent_bound {w s A B C x q u h t δ : ℝ}
    (hw : 0 < w) (wle : w ≤ 1) (hs : 0 < s) (sle : s ≤ 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (split : x ≤ max q u)
    (lower : w * q ≤ A * (h + δ * x))
    (records : t ≤ h + B * q + δ * x)
    (transverse : s * u ≤ C * (h + t))
    (small : thicknessLossConstant A B C * δ ≤ w * s / 2) :
    x ≤ (2 * thicknessLossConstant A B C) * (w * s)⁻¹ * h := by
  let D := thicknessLossConstant A B C
  have hd₁ : A ≤ D := le_max_left _ _
  have hd₂ : C * (2 + B * A) ≤ D := le_max_right _ _
  let F := h + δ * x
  have fpos : 0 ≤ F := by unfold F; positivity
  have hle : w * h ≤ F :=
    (mul_le_of_le_one_left hh wle).trans (le_add_of_nonneg_right (mul_nonneg hd hx))
  have tle : w * t ≤ (1 + B * A) * F := by
    calc
      w * t ≤ w * (F + B * q) := mul_le_mul_of_nonneg_left (by unfold F; linarith) hw.le
      _ = w * F + B * (w * q) := by ring
      _ ≤ F + B * (A * F) := add_le_add (mul_le_of_le_one_left fpos wle)
        (mul_le_mul_of_nonneg_left lower hB)
      _ = (1 + B * A) * F := by ring
  have ule : w * s * u ≤ D * F := by
    calc
      w * s * u = w * (s * u) := mul_assoc _ _ _
      _ ≤ w * (C * (h + t)) := mul_le_mul_of_nonneg_left transverse hw.le
      _ = C * (w * h + w * t) := by ring
      _ ≤ C * (F + (1 + B * A) * F) := mul_le_mul_of_nonneg_left (add_le_add hle tle) hC
      _ = C * (2 + B * A) * F := by ring
      _ ≤ D * F := mul_le_mul_of_nonneg_right hd₂ fpos
  have qle : w * s * q ≤ D * F :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw.le sle) hq).trans
      (lower.trans (mul_le_mul_of_nonneg_right hd₁ fpos))
  have total : w * s * x ≤ D * F := by
    rcases le_max_iff.mp split with l | l
    · exact (mul_le_mul_of_nonneg_left l (mul_pos hw hs).le).trans qle
    · exact (mul_le_mul_of_nonneg_left l (mul_pos hw hs).le).trans ule
  have paid : D * δ * x ≤ w * s / 2 * x := mul_le_mul_of_nonneg_right small hx
  change x ≤ 2 * D * (w * s)⁻¹ * h
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (mul_pos hw hs)]
  unfold F at total
  linarith

#print axioms inverse_of_lower_bound
#print axioms thickness_tangent_bound

end Hilbert16.CleanRoom
