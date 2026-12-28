import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.NormalizedFirstOrderTerminalSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Terminal rational restrictions with the original preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P S : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Normalizing a same-chart physical restriction does not change any
of the full coefficient, scale or clock preparation data.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem RationalDiskData.normalizedData_preparationData_restrictTo_reg
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar) :
    ((D.restrictTo hsub hcoord hscalar).normalizedData
      (fun x hx => R.restrictTo_numerator_ne hsub hcoord hscalar hN hx)).preparationData =
        (D.normalizedData hN).preparationData := rfl

/-- A later actual first-order region uses the original normalized
preparation and its original unit family. The terminal subdivision covers
its entire prepared region, including contacts.
Source: 09-subdivision.tex:355–401,566–573. -/
theorem RationalDiskData.normalized_first_order_terminal_restriction_reg
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar)
    (B : UniformBoxForm S) (horder : B.order ≤ 1)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ S.region, |(S.coordinate x).2| < r)
    {V : Set (Space (a + 1))} (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (hVD : V ⊆ D.base) (hR : R.DefinableOn V)
    (Q : PreparedFamily V (D.normalizedData hN).preparationData)
    (E : RealComplexStrongUnits Q.unit) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ScalarPieceSubdivision (preparedClockPiece S hV hopen Q),
      ∀ k, RegBox (F.piece k) ε := by
  let DS := D.restrictTo hsub hcoord hscalar
  have hNS : ∀ x ∈ S.region,
      (R.restrictTo hsub hcoord hscalar).numerator (clockBasePoint S x) ≠ 0 :=
    fun _ hx => R.restrictTo_numerator_ne hsub hcoord hscalar hN hx
  exact DS.normalized_first_order_terminal_subdivision_reg B horder hNS hNbase hr hroom hstate
    hV hopen hVD (R.restrictTo_definable hsub hcoord hscalar hR) Q E hε

#print axioms RationalDiskData.normalizedData_preparationData_restrictTo_reg
#print axioms RationalDiskData.normalized_first_order_terminal_restriction_reg

end Hilbert16.ScalarSubdivision
