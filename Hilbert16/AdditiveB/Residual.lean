import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.StandardGeometry
import Hilbert16.AdditiveB.Pending.ResidualCoefficientsExist
import Hilbert16.AdditiveB.Pending.ResidualEstimatesOfMajorants
import Hilbert16.AdditiveB.Pending.ResidualProfileRoom
import Hilbert16.AdditiveB.Pending.ResidualRoomChoice
import Hilbert16.AdditiveB.ResidualMajorants
import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.AdditiveB.ResidualRecursion
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The fixed-side residual transformation of the additive equation

The standard lateral geometry with a threshold fixed by the model, the
profile room `κ min 1 ρ`, half the parameter room, and state and fast rooms
that are fixed fractions of the state and profile boxes carry the actual
coefficient system (finite triangular recursion with zero data at the
decaying vertices) and its fixed-side estimates; the fraction is below the
fixed aperture of the standard polygons.
Source: `06-additive.tex:11–15,193–205,247–281,365–415,410–430`; `10-terminal.tex:76–80`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination Hilbert16.AdditiveB Hilbert16.AdditiveA

/-- The residual transformation on rooms that are fixed fractions of the model's boxes.
Source: `06-additive.tex:11–15,247–281,365–415,410–430`; `10-terminal.tex:76–80`. -/
theorem additive_b_residual_transformation_proof :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveBSpec,
      ∃ T : AdditiveBResidualTransformation S,
        κ (additiveBRoomData S) * min 1 S.profileRadius ≤ T.profileRadius ∧
        κ (additiveBRoomData S) * S.profileRadius ≤ T.fastRadius ∧
        κ (additiveBRoomData S) * S.stateRadius ≤ T.stateRadius ∧
        κ (additiveBRoomData S) * S.parameterRadius ≤ T.parameterRadius ∧
        κ (additiveBRoomData S) ≤ T.geometry.tilt := by
  obtain ⟨cs, cf, hcs, hcf, hmaj⟩ := exists_residual_majorants
  obtain ⟨hκ, hrooms⟩ := residual_room_choice cs cf hcs hcf
  refine ⟨residualRoomFraction cs cf, hκ, fun S => ?_⟩
  obtain ⟨hρ, hρsmall, hgrowth, hρcs, hr, hrsmall, hr2, hf, hfsmall, hfS, hle₁, hle₂, hle₃⟩ :=
    hrooms S
  obtain ⟨θ, hθ, hS⟩ := hmaj S
  obtain ⟨G, hGθ, hG⟩ := exists_standard_lateral_geometry θ hθ
  have htilt : residualRoomFraction cs cf (additiveBRoomData S) ≤ G.tilt :=
    calc residualRoomFraction cs cf (additiveBRoomData S)
        ≤ min (cs (additiveBRoomData S)) (cf (additiveBRoomData S)) := min_le_left _ _
      _ ≤ cs (additiveBRoomData S) := min_le_left _ _
      _ ≤ 1 / 64 := (hcs _).2
      _ ≤ G.tilt := by rw [hG.2.2.1]; norm_num
  have hη := half_pos S.parameterRadius_positive
  have hηS := half_lt_self S.parameterRadius_positive
  obtain ⟨C⟩ := exists_residual_coefficients S G hG _ _ _
    (residual_profile_room S G hG _ _ (S.stateRadius / 2) hρ hgrowth) hηS.le
    (half_le_self S.stateRadius_positive.le)
  obtain ⟨M⟩ := hS G hG hGθ.ge _ _ hρ hρcs hη hηS.le C
  obtain ⟨E⟩ := residual_estimates_of_majorants S G _ _ _ _ hr hrsmall.le hf hfS hηS.le
    (residual_profile_room S G hG _ _ _ hρ hgrowth) (C.restrict hr2) M
  exact ⟨residualTransformationOfParts S G _ _ _ _ hρ hρsmall hη hηS hr hrsmall hf hfsmall
    (residual_profile_room S G hG _ _ _ hρ hgrowth)
    ((C.restrict hr2).restrict (le_mul_of_one_le_left hr.le one_le_two)) E,
    le_refl _, hle₁, hle₂, hle₃, htilt⟩

#print axioms additive_b_residual_transformation_proof

end Hilbert16.Blueprint.Packages
