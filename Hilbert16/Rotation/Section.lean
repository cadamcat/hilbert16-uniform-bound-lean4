import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.Basic
/-! # Affine transverse sections in the plane -/

noncomputable section

namespace Hilbert16.Rotation

/-- Linear coordinates adapted to a nonzero planar tangent. -/
structure LinearTransversal (v : Plane) where
  direction : Plane
  normal : Plane →L[ℝ] ℝ
  coordinate : Plane →L[ℝ] ℝ
  normal_direction : normal direction = 0
  coordinate_direction : coordinate direction = 1
  transverse : normal v ≠ 0
  reconstruct : ∀ w, normal w = 0 → coordinate w • direction = w

/-- Every nonzero planar vector has an affine transverse coordinate system. -/
theorem exists_linear_transversal {v : Plane} (hv : v ≠ 0) :
    Nonempty (LinearTransversal v) := by
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := by
      intro hy
      apply hv
      ext <;> assumption
    exact ⟨{
      direction := (1, 0)
      normal := ContinuousLinearMap.snd ℝ ℝ ℝ
      coordinate := ContinuousLinearMap.fst ℝ ℝ ℝ
      normal_direction := rfl
      coordinate_direction := rfl
      transverse := hy
      reconstruct := fun w hw => by ext <;> simpa using hw.symm }⟩
  · exact ⟨{
      direction := (0, 1)
      normal := ContinuousLinearMap.fst ℝ ℝ ℝ
      coordinate := ContinuousLinearMap.snd ℝ ℝ ℝ
      normal_direction := rfl
      coordinate_direction := rfl
      transverse := hx
      reconstruct := fun w hw => by ext <;> simpa using hw.symm }⟩

namespace LinearTransversal

variable {v : Plane} (S : LinearTransversal v)

/-- The affine section through a base point. -/
def parametrize (x : Plane) (r : ℝ) : Plane := x + r • S.direction

@[simp] theorem section_zero (x : Plane) : S.parametrize x 0 = x := by
  simp [parametrize]

@[simp] theorem normal_section (x : Plane) (r : ℝ) :
    S.normal (S.parametrize x r - x) = 0 := by
  simp [parametrize, S.normal_direction]

@[simp] theorem coordinate_section (x : Plane) (r : ℝ) :
    S.coordinate (S.parametrize x r - x) = r := by
  simp [parametrize, S.coordinate_direction]

/-- The section parameterization is globally injective. -/
theorem section_injective (x : Plane) : Function.Injective (S.parametrize x) := by
  intro r s h
  have h' := congrArg (fun y => S.coordinate (y - x)) h
  simpa using h'

/-- The zero set of the affine normal coordinate is precisely the section. -/
theorem section_coordinate {x y : Plane} (hy : S.normal (y - x) = 0) :
    S.parametrize x (S.coordinate (y - x)) = y := by
  simp only [parametrize, S.reconstruct (y - x) hy]
  abel

/-- The section is analytic in its scalar parameter. -/
theorem analyticAt_section (x : Plane) (r : ℝ) : AnalyticAt ℝ (S.parametrize x) r := by
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

/-- Differentiating the section gives its constant direction. -/
theorem hasDerivAt_section (x : Plane) (r : ℝ) :
    HasDerivAt (S.parametrize x) S.direction r := by
  change HasDerivAt (fun s : ℝ => x + s • S.direction) S.direction r
  convert (hasDerivAt_const r x).add ((hasDerivAt_id r).smul_const S.direction) using 1 <;> simp
  funext s
  rfl

end LinearTransversal

end Hilbert16.Rotation
