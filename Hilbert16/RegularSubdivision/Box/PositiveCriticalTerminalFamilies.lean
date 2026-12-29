import Hilbert16.RegularSubdivision.Box.CriticalLowerCoefficientThresholds
import Hilbert16.RegularSubdivision.Box.PreparedScaledContactFirstJets
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.PoleFreeDiskNormalization
import Hilbert16.ScalarSubdivision.LargeRadiusNozeroBoxes
import Hilbert16.ScalarSubdivision.PreparedScaledNozeroBaselines
import Hilbert16.RegularSubdivision.Box.FiniteTerminalUnions
import Hilbert16.ScalarSubdivision.CompactStateProfileMargins
import Hilbert16.ScalarSubdivision.PreparedScaledDerivativeBaselines
import Hilbert16.ScalarSubdivision.PreparedLargeRadiusDomains
import Hilbert16.ScalarSubdivision.CompactStateScalarFactors
import Hilbert16.ScalarSubdivision.TimeProfileSmallCuts
import Hilbert16.ScalarSubdivision.PreparedRationalSelectors
import Hilbert16.ScalarSubdivision.PreparedScaledContactSubdivision
import Hilbert16.ScalarSubdivision.PreparedScaledContactScalar
import Hilbert16.RegularSubdivision.Box.ReclockedUniformBoxes
import Hilbert16.ScalarSubdivision.PreparedSlopeData
/-! # Large-radius terminals in the fixed full critical preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a m M q n : ℕ} {A : PolynomialFieldFamily d a}
    {P S : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}

theorem RegularCriticalBranch.positive_signedNear_restriction_reg
    (C : RegularCriticalBranch P B n θ)
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar) (ν : ℝ) :
    let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
    L.region ⊆ C.positiveCenterPiece.region ∧
      L.coordinate = C.positiveCenterPiece.coordinate ∧
      L.scalar = C.positiveCenterPiece.scalar := by
  dsimp only
  have hclock : clockBasePoint S = clockBasePoint P := clockBasePoint_eq_of_coordinate_eq hcoord
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change x ∈ P.region ∧ clockBasePoint P x ∈ C.center.base ∧
      0 < 1 * ((P.coordinate x).2 - C.center.center (clockBasePoint P x))
    refine ⟨hsub hx.1.1.1, ?_, ?_⟩
    · simpa only [hclock, singletonClockBandCenters] using hx.1.1.2
    · have hpos := (signedNearCenterPiece_state_bounds S C.center ν (stateSign_sign true) hx).1
      rwa [signedNearCenterPiece_coordinate, hcoord, hclock] at hpos
  · funext x
    rw [signedNearCenterPiece_coordinate, C.positiveCenterPiece_coordinate, hcoord, hclock]
    simp only [stateSign, ↓reduceIte, one_mul]
  · funext p z
    rcases z with ⟨τ, u⟩
    rw [signedNearCenterPiece_scalar, hscalar]
    rfl

variable {C : RegularCriticalBranch P B n θ} {R : RationalScalarData P M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

end Hilbert16.ScalarSubdivision
