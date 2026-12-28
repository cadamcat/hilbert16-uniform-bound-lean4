import Hilbert16.AdditiveB.CommonRooms
import Hilbert16.AdditiveB.Residual
import Hilbert16.AdditiveB.SlowCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Pending.AdditiveBExplicitFamily
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.RawPackets.AdditiveBLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Residual additive library families retaining chart sources

The original explicit room bounds precede every residual specification.
Each compatible certificate receives a library together with chart sources
on that same library's selected arrays.
Source: `06-additive.tex:11–15,410–430,1160–1169`; `10-terminal.tex:76–80`.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Choose the original positive room-data fraction before every residual
specification, retaining chart sources on each actual compatible library. -/
theorem additive_b_library_family_explicit_with_forwardPlanSources :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveBSpec,
      ∃ (T : AdditiveBResidualTransformation S) (A : AdditiveBSlowCoefficientLibrary T)
        (P : AdditiveBCommonPrimitives A) (B : AdditiveBLibrarySize P),
        κ (additiveBRoomData S) *
            (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) ≤ B.amplitude ∧
        κ (additiveBRoomData S) * min S.parameterRadius S.stateRadius ≤ B.inputRadius ∧
        κ (additiveBRoomData S) * min S.parameterRadius S.stateRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), B.Compatible C →
          ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryForwardPlanSources L := by
  obtain ⟨κ₁, hκ₁, hT⟩ := Packages.additive_b_residual_transformation_proof
  obtain ⟨κ₂, hκ₂, hA⟩ := Packages.additive_b_slow_coefficients_proof
  obtain ⟨κ₃, hκ₃, hP⟩ := Packages.additive_b_common_primitive_rooms_proof
  obtain ⟨κ₄, hκ₄, hB⟩ := additive_b_retestable_library_with_forwardPlanSources
  refine ⟨fun D => κ₄ D * min (min (min (κ₃ D) 1 * κ₂ D * κ₁ D) (κ₁ D))
      ((min (κ₃ D) 1 * κ₂ D * κ₁ D) * (κ₂ D * κ₁ D)), ?_, ?_⟩
  · intro D
    have hmpos : 0 < min (κ₃ D) 1 * κ₂ D * κ₁ D :=
      mul_pos (mul_pos (lt_min (hκ₃ D) one_pos) (hκ₂ D)) (hκ₁ D)
    exact mul_pos (hκ₄ D)
      (lt_min (lt_min hmpos (hκ₁ D)) (mul_pos hmpos (mul_pos (hκ₂ D) (hκ₁ D))))
  · intro S
    let D := additiveBRoomData S
    have hk₁D := hκ₁ D
    have hk₂D := hκ₂ D
    have hk₃D := hκ₃ D
    have hk₄D := hκ₄ D
    obtain ⟨T, hTprofile, hTfast, hTstate, hTparameter, hTtilt⟩ := hT S
    obtain ⟨A, hAprofile, hAordinary, hAfast⟩ := hA T
    obtain ⟨P, hPprofile, hPordinary⟩ := hP A
    obtain ⟨B, hBamplitude, hBinput, hBparameter, hBcompatible⟩ := hB P
    let m := min (κ₃ D) 1
    have hm_nonneg : 0 ≤ m := le_of_lt (lt_min hk₃D one_pos)
    have hm_le_κ₃ : m ≤ κ₃ D := min_le_left _ _
    have hm_le_one : m ≤ 1 := min_le_right _ _
    have hprofile_nonneg : 0 ≤ min 1 S.profileRadius :=
      le_of_lt (lt_min one_pos S.profileRadius_positive)
    have hprofile_le : min 1 S.profileRadius ≤ S.profileRadius := min_le_right _ _
    have hAprofileLower : κ₂ D * (κ₁ D * min 1 S.profileRadius) ≤ A.formal.profileRadius := by
      calc
        κ₂ D * (κ₁ D * min 1 S.profileRadius) ≤ κ₂ D * T.profileRadius :=
          mul_le_mul_of_nonneg_left hTprofile (le_of_lt hk₂D)
        _ ≤ A.formal.profileRadius := hAprofile
    have hPprofileLower : (m * κ₂ D * κ₁ D) * min 1 S.profileRadius ≤ P.profileRadius := by
      calc
        (m * κ₂ D * κ₁ D) * min 1 S.profileRadius =
            m * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) := by ring
        _ ≤ κ₃ D * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) :=
          mul_le_mul_of_nonneg_right hm_le_κ₃
            (mul_nonneg (le_of_lt hk₂D) (mul_nonneg (le_of_lt hk₁D) hprofile_nonneg))
        _ ≤ κ₃ D * A.formal.profileRadius :=
          mul_le_mul_of_nonneg_left hAprofileLower (le_of_lt hk₃D)
        _ ≤ P.profileRadius := hPprofile
    have hAfastLower : κ₂ D * (κ₁ D * min 1 S.profileRadius) ≤ A.formal.fastRadius := by
      calc
        κ₂ D * (κ₁ D * min 1 S.profileRadius) ≤ κ₂ D * (κ₁ D * S.profileRadius) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprofile_le (le_of_lt hk₁D)) (le_of_lt hk₂D)
        _ ≤ κ₂ D * T.fastRadius :=
          mul_le_mul_of_nonneg_left hTfast (le_of_lt hk₂D)
        _ ≤ A.formal.fastRadius := hAfast
    have hscaledProfileFast :
        m * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) ≤
          min P.profileRadius A.formal.fastRadius := by
      apply le_min
      · calc
          m * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) =
              (m * κ₂ D * κ₁ D) * min 1 S.profileRadius := by ring
          _ ≤ P.profileRadius := hPprofileLower
      · calc
          m * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) ≤
              κ₂ D * (κ₁ D * min 1 S.profileRadius) :=
            (mul_le_mul_of_nonneg_right hm_le_one
              (mul_nonneg (le_of_lt hk₂D) (mul_nonneg (le_of_lt hk₁D) hprofile_nonneg))).trans_eq
                (one_mul _)
          _ ≤ A.formal.fastRadius := hAfastLower
    have hTordinaryMin :
        κ₁ D * min S.parameterRadius S.stateRadius ≤ min T.parameterRadius T.stateRadius := by
      apply le_min
      · calc
          κ₁ D * min S.parameterRadius S.stateRadius ≤ κ₁ D * S.parameterRadius :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hk₁D)
          _ ≤ T.parameterRadius := hTparameter
      · calc
          κ₁ D * min S.parameterRadius S.stateRadius ≤ κ₁ D * S.stateRadius :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hk₁D)
          _ ≤ T.stateRadius := hTstate
    have hAordinaryLower :
        κ₂ D * (κ₁ D * min S.parameterRadius S.stateRadius) ≤ A.formal.ordinaryRadius := by
      calc
        κ₂ D * (κ₁ D * min S.parameterRadius S.stateRadius) ≤
            κ₂ D * min T.parameterRadius T.stateRadius :=
          mul_le_mul_of_nonneg_left hTordinaryMin (le_of_lt hk₂D)
        _ ≤ A.formal.ordinaryRadius := hAordinary
    have hPordinaryLower :
        (m * κ₂ D * κ₁ D) * min S.parameterRadius S.stateRadius ≤ P.ordinaryRadius := by
      calc
        (m * κ₂ D * κ₁ D) * min S.parameterRadius S.stateRadius =
            m * (κ₂ D * (κ₁ D * min S.parameterRadius S.stateRadius)) := by ring
        _ ≤ κ₃ D * (κ₂ D * (κ₁ D * min S.parameterRadius S.stateRadius)) :=
          mul_le_mul_of_nonneg_right hm_le_κ₃
            (mul_nonneg (le_of_lt hk₂D)
              (mul_nonneg (le_of_lt hk₁D)
                (le_of_lt (lt_min S.parameterRadius_positive S.stateRadius_positive))) )
        _ ≤ κ₃ D * A.formal.ordinaryRadius :=
          mul_le_mul_of_nonneg_left hAordinaryLower (le_of_lt hk₃D)
        _ ≤ P.ordinaryRadius := hPordinary
    let α := min (min (m * κ₂ D * κ₁ D) (κ₁ D)) ((m * κ₂ D * κ₁ D) * (κ₂ D * κ₁ D))
    have hα_nonneg : 0 ≤ α :=
      le_min (le_min (mul_nonneg (mul_nonneg hm_nonneg hk₂D.le) hk₁D.le) hk₁D.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hm_nonneg hk₂D.le) hk₁D.le)
          (mul_nonneg hk₂D.le hk₁D.le))
    have hα_le : α ≤ m * κ₂ D * κ₁ D := le_trans (min_le_left _ _) (min_le_left _ _)
    have hα_tilt : α ≤ κ₁ D := le_trans (min_le_left _ _) (min_le_right _ _)
    have hα_shift : α ≤ (m * κ₂ D * κ₁ D) * (κ₂ D * κ₁ D) := min_le_right _ _
    have hratio_nonneg : 0 ≤ min 1 (S.parameterRadius / S.stateRadius) :=
      le_min zero_le_one (div_nonneg S.parameterRadius_positive.le S.stateRadius_positive.le)
    have hratio_le_one : min 1 (S.parameterRadius / S.stateRadius) ≤ 1 := min_le_left _ _
    have hratio_mul :
        min 1 (S.parameterRadius / S.stateRadius) * S.stateRadius ≤
          min S.parameterRadius S.stateRadius := by
      apply le_min
      · calc
          min 1 (S.parameterRadius / S.stateRadius) * S.stateRadius ≤
              (S.parameterRadius / S.stateRadius) * S.stateRadius :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) S.stateRadius_positive.le
          _ = S.parameterRadius := div_mul_cancel₀ _ (ne_of_gt S.stateRadius_positive)
      · calc
          min 1 (S.parameterRadius / S.stateRadius) * S.stateRadius ≤
              1 * S.stateRadius :=
            mul_le_mul_of_nonneg_right hratio_le_one S.stateRadius_positive.le
          _ = S.stateRadius := one_mul _
    have hTstate_le : T.stateRadius ≤ S.stateRadius := by
      linarith [T.stateRadius_small, T.stateRadius_positive]
    have hratio_le_Pord :
        (m * κ₂ D * κ₁ D) * min 1 (S.parameterRadius / S.stateRadius) ≤
          P.ordinaryRadius / T.stateRadius := by
      rw [le_div_iff₀ T.stateRadius_positive]
      calc
        (m * κ₂ D * κ₁ D) * min 1 (S.parameterRadius / S.stateRadius) * T.stateRadius ≤
            (m * κ₂ D * κ₁ D) * min 1 (S.parameterRadius / S.stateRadius) * S.stateRadius :=
          mul_le_mul_of_nonneg_left hTstate_le
            (mul_nonneg (mul_nonneg (mul_nonneg hm_nonneg hk₂D.le) hk₁D.le) hratio_nonneg)
        _ = (m * κ₂ D * κ₁ D) * (min 1 (S.parameterRadius / S.stateRadius) * S.stateRadius) := by
          ring
        _ ≤ (m * κ₂ D * κ₁ D) * min S.parameterRadius S.stateRadius :=
          mul_le_mul_of_nonneg_left hratio_mul
            (mul_nonneg (mul_nonneg hm_nonneg hk₂D.le) hk₁D.le)
        _ ≤ P.ordinaryRadius := hPordinaryLower
    have hamplitudeBase :
        α * min 1 S.profileRadius ≤
          min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt := by
      apply le_min
      · calc
          α * min 1 S.profileRadius ≤ (m * κ₂ D * κ₁ D) * min 1 S.profileRadius :=
            mul_le_mul_of_nonneg_right hα_le hprofile_nonneg
          _ = m * (κ₂ D * (κ₁ D * min 1 S.profileRadius)) := by ring
          _ ≤ min P.profileRadius A.formal.fastRadius := hscaledProfileFast
      · calc
          α * min 1 S.profileRadius ≤ κ₁ D * 1 :=
            mul_le_mul hα_tilt (min_le_left _ _) hprofile_nonneg (le_of_lt hk₁D)
          _ = κ₁ D := mul_one _
          _ ≤ T.geometry.tilt := hTtilt
    have hamplitudeLower :
        α * (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) ≤
          min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := by
      apply le_min
      · calc
          α * (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) ≤
              α * (1 * min 1 S.profileRadius) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hratio_le_one hprofile_nonneg) hα_nonneg
          _ = α * min 1 S.profileRadius := by ring
          _ ≤ min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt := hamplitudeBase
      · calc
          α * (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) ≤
              ((m * κ₂ D * κ₁ D) * (κ₂ D * κ₁ D)) *
                (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) :=
            mul_le_mul_of_nonneg_right hα_shift (mul_nonneg hratio_nonneg hprofile_nonneg)
          _ = ((m * κ₂ D * κ₁ D) * min 1 (S.parameterRadius / S.stateRadius)) *
                (κ₂ D * (κ₁ D * min 1 S.profileRadius)) := by ring
          _ ≤ (P.ordinaryRadius / T.stateRadius) * A.formal.fastRadius :=
            mul_le_mul hratio_le_Pord hAfastLower
              (mul_nonneg hk₂D.le (mul_nonneg hk₁D.le hprofile_nonneg))
              (div_nonneg P.ordinaryRadius_positive.le T.stateRadius_positive.le)
    have hordinaryLower : α * min S.parameterRadius S.stateRadius ≤ P.ordinaryRadius :=
      (mul_le_mul_of_nonneg_right hα_le
        (le_of_lt (lt_min S.parameterRadius_positive S.stateRadius_positive))).trans
          hPordinaryLower
    refine ⟨T, A, P, B, ?_, ?_, ?_, hBcompatible⟩
    · change κ₄ D * α * (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) ≤
          B.amplitude
      calc
        κ₄ D * α * (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) =
            κ₄ D * (α * (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius)) := by
          ring
        _ ≤ κ₄ D * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) :=
          mul_le_mul_of_nonneg_left hamplitudeLower (le_of_lt hk₄D)
        _ ≤ B.amplitude := hBamplitude
    · change κ₄ D * α * min S.parameterRadius S.stateRadius ≤ B.inputRadius
      calc
        κ₄ D * α * min S.parameterRadius S.stateRadius =
            κ₄ D * (α * min S.parameterRadius S.stateRadius) := by ring
        _ ≤ κ₄ D * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_left hordinaryLower (le_of_lt hk₄D)
        _ ≤ B.inputRadius := hBinput
    · change κ₄ D * α * min S.parameterRadius S.stateRadius ≤ B.parameterRadius
      calc
        κ₄ D * α * min S.parameterRadius S.stateRadius =
            κ₄ D * (α * min S.parameterRadius S.stateRadius) := by ring
        _ ≤ κ₄ D * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_left hordinaryLower (le_of_lt hk₄D)
        _ ≤ B.parameterRadius := hBparameter

theorem additive_b_library_family_explicit_with_concretePlanSources :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveBSpec,
      ∃ (T : AdditiveBResidualTransformation S) (A : AdditiveBSlowCoefficientLibrary T)
        (P : AdditiveBCommonPrimitives A) (B : AdditiveBLibrarySize P),
        κ (additiveBRoomData S) *
            (min 1 (S.parameterRadius / S.stateRadius) * min 1 S.profileRadius) ≤ B.amplitude ∧
        κ (additiveBRoomData S) * min S.parameterRadius S.stateRadius ≤ B.inputRadius ∧
        κ (additiveBRoomData S) * min S.parameterRadius S.stateRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), B.Compatible C →
          ∃ L : RetestablePrimitiveLibrary (.additiveB S C), PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨κ, hκ, family⟩ := additive_b_library_family_explicit_with_forwardPlanSources
  refine ⟨κ, hκ, fun S => ?_⟩
  obtain ⟨T, A, P, B, ha, hi, hp, libs⟩ := family S
  exact ⟨T, A, P, B, ha, hi, hp, fun a K C hC =>
    (libs a K C hC).imp fun _ h => h.concretePlans⟩

#print axioms additive_b_library_family_explicit_with_forwardPlanSources

end Hilbert16.RawPackets
