import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.Section
/-! # Oriented area on an affine transversal -/

noncomputable section

namespace Hilbert16.Rotation.LinearTransversal

variable {v : Plane} (S : Hilbert16.Rotation.LinearTransversal v)

/-- A vector with nonzero normal coordinate is linearly independent of the section direction. -/
theorem determinant_direction_ne_zero {w : Plane} (hw : S.normal w ≠ 0) :
    determinant w S.direction ≠ 0 := by
  intro hd
  have hd' : w.1 * S.direction.2 - w.2 * S.direction.1 = 0 := hd
  have hv₁ : S.direction.1 • w = w.1 • S.direction := by
    ext <;> simp <;> nlinarith only [hd']
  have hv₂ : S.direction.2 • w = w.2 • S.direction := by
    ext <;> simp <;> nlinarith only [hd']
  have he₁ : S.direction.1 = 0 := by
    have h := congrArg (fun u : Plane => S.normal u) hv₁
    simp only [map_smul, S.normal_direction, smul_eq_mul, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hw
  have he₂ : S.direction.2 = 0 := by
    have h := congrArg (fun u : Plane => S.normal u) hv₂
    simp only [map_smul, S.normal_direction, smul_eq_mul, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hw
  have he : S.direction = 0 := Prod.ext he₁ he₂
  have hc := S.coordinate_direction
  rw [he, map_zero] at hc
  exact zero_ne_one hc

end Hilbert16.Rotation.LinearTransversal
