import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.MovingCenterRationalData
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.ReflectedRationalData
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.StateReflection
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingRationalData
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Pole-free rational disks through scalar coordinate changes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {R : RationalScalarData P M q} {ρ : ℝ}

namespace RationalDiskData

def onBase (D : RationalDiskData R ρ) (B : Set (Space (a + 1)))
    (hB : Preparation.GloballySubanalytic B) (hsub : B ⊆ D.base)
    (hactual : ∀ x ∈ P.region, clockBasePoint P x ∈ B) : RationalDiskData R ρ where
  base := B
  base_definable := hB
  base_actual := hactual
  radius_positive := D.radius_positive
  state_small := D.state_small
  denominator_regular v hv := D.denominator_regular v (hsub hv)

/-- A signed moving center keeps a pole-free disk whenever its translated
larger disk fits inside the old disk. Source: 09-subdivision.tex:403–419. -/
def movingCenter (D : RationalDiskData R ρ) (c : Space a → ℝ → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (U : MovingCenterDomain P c σ)
    {r : ℝ} (hr : 0 < r)
    (hroom : ∀ v ∈ D.base, |c (Fin.init v) (v (Fin.last a))| + 2 * r ≤ 2 * ρ)
    (hstate : ∀ x ∈ U.region, |((movingCenterPiece P c hσ U).coordinate x).2| < r) :
    RationalDiskData (R.movingCenter c hσ U) r where
  base := D.base
  base_definable := D.base_definable
  base_actual x hx := by
    rw [movingCenterPiece_clockBasePoint]
    exact D.base_actual x (U.subset hx)
  radius_positive := hr
  state_small := hstate
  denominator_regular v hv z hz := by
    change (translatedPolynomial (R.denominator v) (c (Fin.init v) (v (Fin.last a))) σ).eval₂
      Complex.ofRealHom z ≠ 0
    rw [eval₂_translatedPolynomial]
    apply D.denominator_regular v hv
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    have hnorm : ‖(σ : ℂ) * z‖ = ‖z‖ := by
      rcases hσ with rfl | rfl <;> simp
    calc
      ‖(c (Fin.init v) (v (Fin.last a)) : ℂ) + (σ : ℂ) * z‖ ≤
          |c (Fin.init v) (v (Fin.last a))| + ‖z‖ := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, hnorm] using
          norm_add_le (c (Fin.init v) (v (Fin.last a)) : ℂ) ((σ : ℂ) * z)
      _ < |c (Fin.init v) (v (Fin.last a))| + 2 * r := by linarith
      _ ≤ 2 * ρ := hroom v hv

/-- State scaling carries the exact rational denominator, including its
nonzero scale factor, to a smaller fixed disk.
Source: 09-subdivision.tex:479–493. -/
def stateScaling (D : RationalDiskData R ρ) (s : Space a → ℝ → ℝ)
    (U : StateScalingDomain P s) {r : ℝ} (hr : 0 < r)
    (hs : ∀ v ∈ D.base, s (Fin.init v) (v (Fin.last a)) ≠ 0)
    (hroom : ∀ v ∈ D.base, |s (Fin.init v) (v (Fin.last a))| * (2 * r) ≤ 2 * ρ)
    (hstate : ∀ x ∈ U.region, |((stateScalingPiece P s U).coordinate x).2| < r) :
    RationalDiskData (R.stateScaling s U) r where
  base := D.base
  base_definable := D.base_definable
  base_actual x hx := by
    rw [stateScalingPiece_clockBasePoint]
    exact D.base_actual x (U.subset hx)
  radius_positive := hr
  state_small := hstate
  denominator_regular v hv z hz := by
    change (rescaledDenominator (R.denominator v) (s (Fin.init v) (v (Fin.last a)))).eval₂
      Complex.ofRealHom z ≠ 0
    rw [eval₂_rescaledDenominator]
    apply mul_ne_zero (by exact_mod_cast hs v hv)
    apply D.denominator_regular v hv
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_left hz (abs_pos.mpr (hs v hv))).trans_le (hroom v hv)

def reflection (D : RationalDiskData R ρ) : RationalDiskData R.reflection ρ where
  base := D.base
  base_definable := D.base_definable
  base_actual x hx := by
    rw [stateReflectionPiece_clockBasePoint]
    exact D.base_actual x hx
  radius_positive := D.radius_positive
  state_small x hx := by
    simpa only [stateReflectionPiece_coordinate, abs_neg] using D.state_small x hx
  denominator_regular v hv z hz := by
    change (translatedPolynomial (R.denominator v) 0 (-1)).eval₂ Complex.ofRealHom z ≠ 0
    rw [eval₂_translatedPolynomial]
    simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, zero_add]
    exact D.denominator_regular v hv (-z)
      (by simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hz)

/-- Reclocking pulls the coefficient base back by the actual inverse
clock and leaves the complex state disk unchanged.
Source: 09-subdivision.tex:384–401. -/
def clockChange (D : RationalDiskData R ρ) (c : Space a → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (U : ClockChangeDomain P c σ)
    (hbase : Preparation.GloballySubanalytic (previousClockBase c σ ⁻¹' D.base)) :
    RationalDiskData (R.clockChange c hσ U) ρ where
  base := previousClockBase c σ ⁻¹' D.base
  base_definable := hbase
  base_actual x hx := by
    change previousClockBase c σ (clockBasePoint (clockChangePiece P c hσ U) x) ∈ D.base
    rw [previousClockBase_actual]
    exact D.base_actual x (U.subset hx)
  radius_positive := D.radius_positive
  state_small x hx := D.state_small x (U.subset hx)
  denominator_regular v hv := D.denominator_regular (previousClockBase c σ v) hv

end RationalDiskData

#print axioms RationalDiskData.onBase
#print axioms RationalDiskData.movingCenter
#print axioms RationalDiskData.stateScaling
#print axioms RationalDiskData.reflection
#print axioms RationalDiskData.clockChange

end Hilbert16.ScalarSubdivision
