import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Overlapping physical inner and outer prepared regimes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

/-- The far threshold H and inner radius 2H overlap. Thus every actual
positive state in a small-scale region belongs to an open outer or inner
piece, including equality with the far threshold.
Source: 09-subdivision.tex:467–493,566–573. -/
theorem prepared_outer_or_inner (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N)
    (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
    {H δ η : ℝ} (hH : 0 < H) {x : Space (a + 2)}
    (hx : x ∈ preparedClockRegion P V) (hstate : 0 < (P.coordinate x).2)
    (hroom : (P.coordinate x).2 < η)
    (hscale : 0 < preparedScaleValue P Q i x)
    (hsmall : preparedScaleValue P Q i x < δ) :
    x ∈ preparedOuterRegion P Q i H η ∨
      x ∈ preparedInnerCoreRegion P hV hopen Q i hne δ (2 * H) := by
  by_cases hfar : H * preparedScaleValue P Q i x < (P.coordinate x).2
  · exact Or.inl ⟨hx, hstate, hfar, hroom⟩
  · refine Or.inr ⟨hx, hscale, hsmall, ?_⟩
    rw [preparedStatePiece_coordinate P hV hopen Q i hne hx]
    have hrep : PreparedFamily.pureRepresentative Q i (clockBasePoint P x) =
        preparedScaleValue P Q i x := by
      rw [PreparedFamily.pureRepresentative_eq_clockScale Q i hx.2]
      simp only [preparedScaleValue, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
    change |(P.coordinate x).2 / PreparedFamily.pureRepresentative Q i (clockBasePoint P x)| < 2 * H
    rw [hrep, abs_of_pos (div_pos hstate hscale), div_lt_iff₀ hscale]
    nlinarith [le_of_not_gt hfar, mul_pos hH hscale]

/-- A vanishing prepared scale puts every positive state directly in
the open outer regime; no division by that scale is performed. -/
theorem prepared_outer_of_zero_scale (Q : PreparedFamily V f) (i : Fin N)
    {H η : ℝ} {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V)
    (hstate : 0 < (P.coordinate x).2) (hroom : (P.coordinate x).2 < η)
    (hscale : preparedScaleValue P Q i x = 0) :
    x ∈ preparedOuterRegion P Q i H η := by
  refine ⟨hx, hstate, ?_, hroom⟩
  simpa only [hscale, mul_zero] using hstate

#print axioms prepared_outer_or_inner
#print axioms prepared_outer_of_zero_scale

end Hilbert16.ScalarSubdivision
