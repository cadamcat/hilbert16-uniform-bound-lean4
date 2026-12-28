import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.ScalarSubdivision.SignedShear
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingGeometry
/-! # Actual moving-center and inner scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def positiveCenterPiece (C : RegularCriticalBranch P B n θ) : ScalarIdentityPiece A :=
  clockBandPiece P C.center (Or.inl rfl)

theorem positiveCenterPiece_coordinate (C : RegularCriticalBranch P B n θ)
    (x : Space (a + 2)) :
    C.positiveCenterPiece.coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 - C.center.center (clockBasePoint P x)) := by
  simp only [positiveCenterPiece, clockBandPiece, movingCenterPiece, movingCenterCoordinate,
    signedShear, ClockBandCenter.value, clockBasePoint_eq, one_mul]

/-- The translated complex field agrees with the actual physical scalar
field on every represented point. Source: 09-subdivision.tex:403–419. -/
theorem translatedExtension_actual (C : RegularCriticalBranch P B n θ)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    C.translatedExtension (clockBasePoint P x) (C.positiveCenterPiece.coordinate x).2 =
      (C.positiveCenterPiece.scalar (fun j => x (Fin.castAdd 2 j))
        (C.positiveCenterPiece.coordinate x) : ℂ) := by
  have hB := B.actual x hx
  have hcancel (c u : ℝ) : c + (u - c) = u := by ring
  simp only [translatedExtension, shiftedExtension, positiveCenterPiece,
    clockBandPiece, movingCenterPiece, movingCenterCoordinate, movingCenterScalar,
    signedShear, signedShearInverse, ClockBandCenter.value, clockDerivative, clockBasePoint_eq,
    Fin.init_snoc, Fin.snoc_last, one_mul, add_sub_cancel_left]
  rw [← Complex.ofReal_add]
  simp only [hcancel]
  rw [hB]
  push_cast
  rfl

/-- Scaling an actual centered chart gives the same full inner extension,
with its true logarithmic derivative. Source: 09-subdivision.tex:479–493. -/
theorem innerExtension_actual (C : RegularCriticalBranch P B n θ)
    (s : Space a → ℝ → ℝ) (D : StateScalingDomain C.positiveCenterPiece s)
    {x : Space (a + 2)} (hx : x ∈ D.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let γ := τ * deriv (s p) τ / s p τ
    let Q := stateScalingPiece C.positiveCenterPiece s D
    C.innerExtension (clockBasePoint P x) 1 (s p τ) γ (Q.coordinate x).2 =
      (Q.scalar p (Q.coordinate x) : ℂ) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := (P.coordinate x).1
  let u := (C.positiveCenterPiece.coordinate x).2
  have hne : s p τ ≠ 0 := D.scale_nonzero x hx
  have hnec : (s p τ : ℂ) ≠ 0 := by exact_mod_cast hne
  have hold : x ∈ P.region := (D.subset hx).1
  have hactual := C.translatedExtension_actual hold
  have harg : (s p τ : ℂ) * ((u / s p τ : ℝ) : ℂ) = (u : ℂ) := by
    push_cast
    field_simp [hnec]
  change (1 : ℂ) * C.translatedExtension (clockBasePoint P x)
    ((s p τ : ℂ) * ((u / s p τ : ℝ) : ℂ)) / (s p τ : ℂ) -
      (τ * deriv (s p) τ / s p τ : ℝ) * ((u / s p τ : ℝ) : ℂ) =
        (C.positiveCenterPiece.scalar p
          (stateScalingInverse (s p) (stateScaling (s p) (C.positiveCenterPiece.coordinate x))) /
            s p τ - τ * deriv (s p) τ / s p τ * (u / s p τ) : ℝ)
  rw [harg, stateScaling_leftInverse (s p) (C.positiveCenterPiece.coordinate x) hne,
    one_mul, hactual]
  push_cast
  rfl

end RegularCriticalBranch

#print axioms RegularCriticalBranch.positiveCenterPiece
#print axioms RegularCriticalBranch.translatedExtension_actual
#print axioms RegularCriticalBranch.innerExtension_actual

end Hilbert16.ScalarSubdivision
