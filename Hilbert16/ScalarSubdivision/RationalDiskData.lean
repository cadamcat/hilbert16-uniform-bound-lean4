import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RationalAnalytic
/-! # Larger pole-free disks retained by actual rational scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The coefficient base contains every actual clock point, and the
denominator has no zero on the specified larger state disk.
Source: 09-subdivision.tex:278–289,326–340. -/
structure RationalDiskData (R : RationalScalarData P M q) (ρ : ℝ) where
  base : Set (Space (a + 1))
  base_definable : Preparation.GloballySubanalytic base
  base_actual : ∀ x ∈ P.region, clockBasePoint P x ∈ base
  radius_positive : 0 < ρ
  state_small : ∀ x ∈ P.region, |(P.coordinate x).2| < ρ
  denominator_regular : ∀ v ∈ base, ∀ z ∈ Metric.ball (0 : ℂ) (2 * ρ),
    (R.denominator v).eval₂ Complex.ofRealHom z ≠ 0

namespace RationalDiskData

variable {R : RationalScalarData P M q} {ρ : ℝ}

theorem denominator_center_ne (D : RationalDiskData R ρ)
    {v : Space (a + 1)} (hv : v ∈ D.base) : (R.denominator v).eval 0 ≠ 0 := by
  have h := D.denominator_regular v hv 0 (Metric.mem_ball_self (by linarith [D.radius_positive]))
  change (R.denominator v).eval₂ Complex.ofRealHom (Complex.ofRealHom 0) ≠ 0 at h
  rw [Polynomial.eval₂_at_apply] at h
  intro hz
  exact h (by rw [hz, map_zero])

/-- Shrinking a disk retains its exact denominator on the same base;
the physical state cut must fit the new smaller interval.
Source: 09-subdivision.tex:345–347. -/
def shrink (D : RationalDiskData R ρ) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r) : RationalDiskData R r where
  base := D.base
  base_definable := D.base_definable
  base_actual := D.base_actual
  radius_positive := hr
  state_small := hstate
  denominator_regular v hv z hz := D.denominator_regular v hv z
    ((Metric.ball_subset_ball (by linarith : 2 * r ≤ 2 * ρ)) hz)

end RationalDiskData

end Hilbert16.ScalarSubdivision
