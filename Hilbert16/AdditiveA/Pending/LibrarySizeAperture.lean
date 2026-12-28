import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-! # Numerical input bounds of the damped additive library below the lateral aperture -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The proof of `exists_library_size` (`Pending/LibrarySize.lean`) with
`m := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt` in place of
`min P.profileRadius A.formal.fiberRadius`: one more `min_le_left` gives `m ≤ P.profileRadius` and
`m ≤ A.formal.fiberRadius`, so every room condition holds as before (`L.geometry.tilt < 1/8` keeps
`κ m < 1/4`). Same proof shape as the proved residual analogue
`Hilbert16.AdditiveB.exists_residual_library_size_aperture`
(`AdditiveB/Pending/ResidualLibraryAperture.lean`). -/
/-- Any positive fraction at most `1/32` of the common profile and fiber rooms and of the lateral
aperture, with the parameter fraction of the common parameter room and a threshold beyond the
model's, gives numerical input bounds of the damped additive library.
Source: `06-additive.tex:11–15,193–205`; `10-terminal.tex:76–80`. -/
theorem exists_library_size_aperture {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (κ θ : ℝ)
    (hκ : 0 < κ) (hκsmall : κ ≤ 1 / 32) (hθ : max 1 L.geometry.threshold < θ) :
    ∃ B : AdditiveALibrarySize P, B.threshold = θ ∧
      B.amplitude = κ * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ∧
      B.parameterRadius = κ * P.parameterRadius := by
  let m : ℝ := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt
  have hm : 0 < m :=
    lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hfactor : 16 * κ ≤ (1 / 2 : ℝ) := by linarith
  have hampBound : 16 * (κ * m) ≤ m / 2 := by
    calc
      16 * (κ * m) = (16 * κ) * m := by ring
      _ ≤ (1 / 2) * m := mul_le_mul_of_nonneg_right hfactor hm.le
      _ = m / 2 := by ring
  have hscaled_lt (r : ℝ) (hmr : m ≤ r) (hr : 0 < r) :
      16 * (κ * m) < r := by
    calc
      16 * (κ * m) ≤ m / 2 := hampBound
      _ = (1 / 2 : ℝ) * m := by ring
      _ ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_left hmr (by norm_num)
      _ = r / 2 := by ring
      _ < r := by linarith
  have hPprofile : 16 * (κ * m) < P.profileRadius := by
    apply hscaled_lt
    · dsimp [m]
      exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact P.profileRadius_positive
  have hFiber : 16 * (κ * m) < A.formal.fiberRadius := by
    apply hscaled_lt
    · dsimp [m]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact A.formal.fiberRadius_positive
  have hTilt : m ≤ L.geometry.tilt := by
    dsimp [m]
    exact min_le_right _ _
  have hampTilt : 16 * (κ * m) < L.geometry.tilt := hscaled_lt _ hTilt L.geometry.tilt_positive
  have hampSmall : κ * m < 1 / 4 := by
    linarith [hampTilt, L.geometry.tilt_small]

  have hPprofileFormal : P.profileRadius < A.formal.profileRadius := by
    linarith [P.profile_inside, P.profileRadius_positive]
  have hFormalProfileL : A.formal.profileRadius < L.profileRadius := by
    linarith [A.formal.profileRoom, A.formal.profileRadius_positive]
  have hLprofileS : L.profileRadius < S.profileRadius :=
    lt_of_lt_of_le L.profileRadius_small (min_le_left S.profileRadius (1 / 4))
  have hprofileFormal : 16 * (κ * m) < A.formal.profileRadius :=
    lt_trans hPprofile hPprofileFormal
  have hprofileL : 16 * (κ * m) < L.profileRadius :=
    lt_trans hprofileFormal hFormalProfileL
  have hprofileS : 16 * (κ * m) < S.profileRadius :=
    lt_trans hprofileL hLprofileS

  have hfiberL : A.formal.fiberRadius < L.stateRadius := by
    linarith [A.formal.fiberRadius_smaller, L.stateRadius_positive]
  have hstateL : 16 * (κ * m) < L.stateRadius := lt_trans hFiber hfiberL
  have hstateS : L.stateRadius < S.stateRadius := by
    linarith [L.stateRadius_small, S.stateRadius_positive]
  have hstateSpec : 16 * (κ * m) < S.stateRadius := lt_trans hstateL hstateS

  have hparamBound : 16 * (κ * P.parameterRadius) ≤ P.parameterRadius / 2 := by
    calc
      16 * (κ * P.parameterRadius) = (16 * κ) * P.parameterRadius := by ring
      _ ≤ (1 / 2) * P.parameterRadius :=
        mul_le_mul_of_nonneg_right hfactor P.parameterRadius_positive.le
      _ = P.parameterRadius / 2 := by ring
  have hparamP : 16 * (κ * P.parameterRadius) < P.parameterRadius := by
    calc
      16 * (κ * P.parameterRadius) ≤ P.parameterRadius / 2 := hparamBound
      _ < P.parameterRadius := by linarith [P.parameterRadius_positive]
  have hPparameterFormal : P.parameterRadius < A.formal.parameterRadius := by
    linarith [P.parameter_inside, P.parameterRadius_positive]
  have hFormalParameterL : A.formal.parameterRadius < L.parameterRadius := by
    linarith [A.formal.parameterRoom, A.formal.parameterRadius_positive]
  have hparameterFormal : 16 * (κ * P.parameterRadius) < A.formal.parameterRadius :=
    lt_trans hparamP hPparameterFormal
  have hparameterL : 16 * (κ * P.parameterRadius) < L.parameterRadius :=
    lt_trans hparameterFormal hFormalParameterL
  have hparameterS : L.parameterRadius < S.parameterRadius := by
    linarith [L.parameterRadius_small, S.parameterRadius_positive]
  have hparameterSpec : 16 * (κ * P.parameterRadius) < S.parameterRadius :=
    lt_trans hparameterL hparameterS

  refine ⟨{
    threshold := θ
    threshold_large := hθ
    amplitude := κ * m
    amplitude_positive := mul_pos hκ hm
    amplitude_small := hampSmall
    profile_room := lt_min hprofileS
      (lt_min hprofileL (lt_min hprofileFormal hPprofile))
    state_room := lt_min hstateSpec (lt_min hstateL hFiber)
    parameterRadius := κ * P.parameterRadius
    parameterRadius_positive := mul_pos hκ P.parameterRadius_positive
    parameter_room := lt_min hparameterSpec (lt_min hparameterFormal hparamP)
  }, rfl, ?_, rfl⟩
  simp [m]

end Hilbert16.AdditiveA
