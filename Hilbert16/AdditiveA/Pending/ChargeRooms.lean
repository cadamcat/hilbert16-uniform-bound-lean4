import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The rooms of the charge description of the continued damped passage
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `additiveAChargeFraction = passageFraction` (`passageFraction_pos`). Unfold
`additiveAChargeTheta0 = Φ.threshold + 2`, `additiveAChargeSlope0 = max 1 Φ.slope + 1`,
`additiveAChargeAngle0 = min Φ.angle (tilt / 64) / 2`; use `Φ.threshold_large`
(`max 1 L.threshold < Φ.threshold`), `Φ.angle_positive`, `L.geometry.tilt_positive`, `min_le_left`,
`min_le_right`, `le_max_left`, `le_max_right`, `linarith`. -/
/-- The room fraction is positive, and the clock rooms of the charge description lie inside the
rooms of the continued passage and of its passage rooms, with margins.
Source: `06-additive.tex:129–170`. -/
theorem additiveAChargeRooms_spec :
    (∀ D, 0 < additiveAChargeFraction D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} {P : AdditiveACommonPrimitives A} {c' θ : ℝ}
      (Φ : AdditiveAComplexPassage P c' θ),
      Φ.threshold ≤ additiveAChargeTheta0 Φ ∧
      max 1 L.geometry.threshold + 2 ≤ additiveAChargeTheta0 Φ ∧
      max 1 Φ.slope ≤ additiveAChargeSlope0 Φ ∧ 1 ≤ additiveAChargeSlope0 Φ ∧
      0 < additiveAChargeAngle0 Φ ∧ additiveAChargeAngle0 Φ ≤ Φ.angle ∧
      additiveAChargeAngle0 Φ ≤ L.geometry.tilt / 64 := by
  refine ⟨?_, ?_⟩
  · intro D
    simpa [additiveAChargeFraction] using passageFraction_pos D
  · intro S L A P c' θ Φ
    have htilt : 0 < L.geometry.tilt / 64 :=
      div_pos L.geometry.tilt_positive (by norm_num)
    have hmin : 0 < min Φ.angle (L.geometry.tilt / 64) :=
      lt_min Φ.angle_positive htilt
    have hminAngle := min_le_left Φ.angle (L.geometry.tilt / 64)
    have hminTilt := min_le_right Φ.angle (L.geometry.tilt / 64)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [additiveAChargeTheta0]
      linarith
    · dsimp [additiveAChargeTheta0]
      linarith [Φ.threshold_large]
    · dsimp [additiveAChargeSlope0]
      linarith
    · dsimp [additiveAChargeSlope0]
      linarith [le_max_left 1 Φ.slope]
    · dsimp [additiveAChargeAngle0]
      exact div_pos hmin (by norm_num)
    · dsimp [additiveAChargeAngle0]
      linarith
    · dsimp [additiveAChargeAngle0]
      linarith

end Hilbert16.AdditiveA
