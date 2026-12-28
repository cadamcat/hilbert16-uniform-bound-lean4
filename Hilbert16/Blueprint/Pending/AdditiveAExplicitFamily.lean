import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitiveRooms
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveARetestableLibrary
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
/-! # The damped additive library family with explicit rooms -/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/- Proof sketch. Take the four constants κ₁ (`additive_a_lateral_linearization`, which now
also gives κ₁ D ≤ L.geometry.tilt), κ₂ (`additive_a_slow_coefficients`), κ₃
(`additive_a_common_primitive_rooms`), κ₄ (`additive_a_retestable_library`, whose amplitude
bound is now κ₄ D * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt) and put
κ D := min (κ₄ D * min (κ₃ D) 1 * κ₂ D * κ₁ D) (κ₄ D * κ₁ D) (positive). With
M := min (min 1 S.profileRadius) S.stateRadius (0 < M ≤ 1), chain the room bounds as before:
min (κ₃ D) 1 * κ₂ D * κ₁ D * M ≤ min P.profileRadius A.formal.fiberRadius, and
κ₁ D * M ≤ κ₁ D ≤ L.geometry.tilt; so κ D * M ≤ κ₄ D * min (min ..) tilt ≤ B.amplitude
(le_min of the two, mul_le_mul_of_nonneg_left). Parameter bound: κ D ≤ the first term, then the
old chain κ₄ κ₃ κ₂ κ₁ · S.parameterRadius ≤ B.parameterRadius with min (κ₃ D) 1 ≤ κ₃ D. -/
/-- Every damped additive model has a constructed library whose amplitude and
parameter bounds are explicit fractions of its boxes, at a constant depending
only on its room data. Source: `06-additive.tex:11–15,410–430`;
`10-terminal.tex:76–80`. -/
theorem additive_a_library_family_explicit :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveASpec,
      ∃ (L : AdditiveALateralLinearization S) (A : AdditiveASlowCoefficientLibrary L)
        (P : AdditiveACommonPrimitives A) (B : AdditiveALibrarySize P),
        κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤ B.amplitude ∧
        κ (additiveARoomData S) * S.parameterRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
          Nonempty (RetestablePrimitiveLibrary (.additiveA S C)) := by
  obtain ⟨κ₁, hκ₁, hL⟩ := Packages.additive_a_lateral_linearization
  obtain ⟨κ₂, hκ₂, hA⟩ := Packages.additive_a_slow_coefficients
  obtain ⟨κ₃, hκ₃, hP⟩ := Packages.additive_a_common_primitive_rooms
  obtain ⟨κ₄, hκ₄, hB⟩ := Packages.additive_a_retestable_library
  refine ⟨fun D => κ₄ D * min ((min (κ₃ D) 1) * κ₂ D * κ₁ D) (κ₁ D), ?_, ?_⟩
  · intro D
    exact mul_pos (hκ₄ D)
      (lt_min (mul_pos (mul_pos (lt_min (hκ₃ D) one_pos) (hκ₂ D)) (hκ₁ D)) (hκ₁ D))
  · intro S
    let D := additiveARoomData S
    have hk₁ := hκ₁ D
    have hk₂ := hκ₂ D
    have hk₃ := hκ₃ D
    have hk₄ := hκ₄ D
    obtain ⟨L, hLprofile, hLstate, hLparameter, hLtilt⟩ := hL S
    obtain ⟨A, hAprofile, hAfiber, hAparameter⟩ := hA L
    obtain ⟨P, hPprofile, hPparameter⟩ := hP A
    obtain ⟨B, hBamplitude, hBparameter, hBcompatible⟩ := hB P
    let m := min (κ₃ D) 1
    let α := min (m * κ₂ D * κ₁ D) (κ₁ D)
    let r := min (min 1 S.profileRadius) S.stateRadius
    have hmpos : 0 < m := by
      dsimp [m]
      exact lt_min hk₃ one_pos
    have hmle₃ : m ≤ κ₃ D := min_le_left _ _
    have hmle₁ : m ≤ 1 := min_le_right _ _
    have hrpos : 0 < r := by
      dsimp [r]
      exact lt_min (lt_min one_pos S.profileRadius_positive) S.stateRadius_positive
    have hrnonneg : 0 ≤ r := hrpos.le
    have hrprofile : r ≤ min 1 S.profileRadius := min_le_left _ _
    have hrstate : r ≤ S.stateRadius := min_le_right _ _
    have hrone : r ≤ 1 := hrprofile.trans (min_le_left _ _)
    have hprofileRoomNonneg : 0 ≤ min 1 S.profileRadius :=
      (lt_min one_pos S.profileRadius_positive).le
    have hmnonneg : 0 ≤ m := hmpos.le
    have hαprofile : α ≤ m * κ₂ D * κ₁ D := min_le_left _ _
    have hαstate : α ≤ κ₂ D * κ₁ D := by
      calc
        α ≤ m * κ₂ D * κ₁ D := min_le_left _ _
        _ = m * (κ₂ D * κ₁ D) := by ring
        _ ≤ 1 * (κ₂ D * κ₁ D) :=
          mul_le_mul_of_nonneg_right hmle₁
            (mul_nonneg hk₂.le hk₁.le)
        _ = κ₂ D * κ₁ D := one_mul _
    have hαtilt : α ≤ κ₁ D := min_le_right _ _
    have hαparameter : α ≤ κ₃ D * (κ₂ D * κ₁ D) := by
      calc
        α ≤ m * κ₂ D * κ₁ D := min_le_left _ _
        _ = m * (κ₂ D * κ₁ D) := by ring
        _ ≤ κ₃ D * (κ₂ D * κ₁ D) :=
          mul_le_mul_of_nonneg_right hmle₃
            (mul_nonneg hk₂.le hk₁.le)
    have hAprofileLower : κ₂ D * (κ₁ D * min 1 S.profileRadius) ≤ A.formal.profileRadius := by
      calc
        κ₂ D * (κ₁ D * min 1 S.profileRadius) ≤ κ₂ D * L.profileRadius :=
          mul_le_mul_of_nonneg_left hLprofile hk₂.le
        _ ≤ A.formal.profileRadius := hAprofile
    have hPprofileLower :
        (m * κ₂ D * κ₁ D) * min 1 S.profileRadius ≤ P.profileRadius := by
      calc
        (m * κ₂ D * κ₁ D) * min 1 S.profileRadius =
            m * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) := by ring
        _ ≤ κ₃ D * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) :=
          mul_le_mul_of_nonneg_right hmle₃
            (mul_nonneg hk₂.le (mul_nonneg hk₁.le hprofileRoomNonneg))
        _ ≤ κ₃ D * A.formal.profileRadius :=
          mul_le_mul_of_nonneg_left hAprofileLower hk₃.le
        _ ≤ P.profileRadius := hPprofile
    have hAfiberLower : κ₂ D * (κ₁ D * S.stateRadius) ≤ A.formal.fiberRadius := by
      calc
        κ₂ D * (κ₁ D * S.stateRadius) ≤ κ₂ D * L.stateRadius :=
          mul_le_mul_of_nonneg_left hLstate hk₂.le
        _ ≤ A.formal.fiberRadius := hAfiber
    have hScaledRoom : α * r ≤ min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt := by
      apply le_min
      apply le_min
      · calc
          α * r ≤ (m * κ₂ D * κ₁ D) * r :=
            mul_le_mul_of_nonneg_right hαprofile hrnonneg
          _ ≤ (m * κ₂ D * κ₁ D) * min 1 S.profileRadius :=
            mul_le_mul_of_nonneg_left hrprofile
              (mul_nonneg (mul_nonneg hmnonneg hk₂.le) hk₁.le)
          _ ≤ P.profileRadius := hPprofileLower
      · calc
          α * r ≤ (κ₂ D * κ₁ D) * r :=
            mul_le_mul_of_nonneg_right hαstate hrnonneg
          _ ≤ (κ₂ D * κ₁ D) * S.stateRadius :=
            mul_le_mul_of_nonneg_left hrstate (mul_nonneg hk₂.le hk₁.le)
          _ = κ₂ D * (κ₁ D * S.stateRadius) := by ring
          _ ≤ A.formal.fiberRadius := hAfiberLower
      · calc
          α * r ≤ κ₁ D * r := mul_le_mul_of_nonneg_right hαtilt hrnonneg
          _ ≤ κ₁ D * 1 := mul_le_mul_of_nonneg_left hrone hk₁.le
          _ = κ₁ D := by ring
          _ ≤ L.geometry.tilt := hLtilt
    have hAparameterLower :
        κ₂ D * (κ₁ D * S.parameterRadius) ≤ A.formal.parameterRadius := by
      calc
        κ₂ D * (κ₁ D * S.parameterRadius) ≤ κ₂ D * L.parameterRadius :=
          mul_le_mul_of_nonneg_left hLparameter hk₂.le
        _ ≤ A.formal.parameterRadius := hAparameter
    have hPparameterLower :
        κ₃ D * (κ₂ D * (κ₁ D * S.parameterRadius)) ≤ P.parameterRadius := by
      calc
        κ₃ D * (κ₂ D * (κ₁ D * S.parameterRadius)) ≤
            κ₃ D * A.formal.parameterRadius :=
          mul_le_mul_of_nonneg_left hAparameterLower hk₃.le
        _ ≤ P.parameterRadius := hPparameter
    have hScaledParameter : α * S.parameterRadius ≤ P.parameterRadius := by
      calc
        α * S.parameterRadius ≤
            (κ₃ D * (κ₂ D * κ₁ D)) * S.parameterRadius :=
          mul_le_mul_of_nonneg_right hαparameter S.parameterRadius_positive.le
        _ = κ₃ D * (κ₂ D * (κ₁ D * S.parameterRadius)) := by ring
        _ ≤ P.parameterRadius := hPparameterLower
    refine ⟨L, A, P, B, ?_, ?_, hBcompatible⟩
    · change (κ₄ D * α) * r ≤ B.amplitude
      calc
        (κ₄ D * α) * r = κ₄ D * (α * r) := by ring
        _ ≤ κ₄ D * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
          mul_le_mul_of_nonneg_left hScaledRoom hk₄.le
        _ ≤ B.amplitude := hBamplitude
    · change κ₄ D * α * S.parameterRadius ≤ B.parameterRadius
      calc
        κ₄ D * α * S.parameterRadius = κ₄ D * (α * S.parameterRadius) := by ring
        _ ≤ κ₄ D * P.parameterRadius :=
          mul_le_mul_of_nonneg_left hScaledParameter hk₄.le
        _ ≤ B.parameterRadius := hBparameter

end Hilbert16.Blueprint.Elimination
