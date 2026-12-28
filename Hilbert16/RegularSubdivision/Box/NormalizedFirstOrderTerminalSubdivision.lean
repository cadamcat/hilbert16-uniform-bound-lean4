import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.NormalizedFirstOrderTerminalContact
import Hilbert16.RegularSubdivision.Box.PreparedScaledContactTerminal
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactRealRationalCoefficients
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.NormalizedRationalBoxJets
import Hilbert16.ScalarSubdivision.PoleFreeDiskNormalization
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Complete terminal subdivisions of first-order rational boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Every retained nonzero rational box of order at most one has a
complete terminal subdivision after one fixed coefficient preparation.
The larger pole-free disk supplies the compact data, and the contact
width follows the finite nozero and regular-root rooms.
Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_first_order_terminal_subdivision_reg
    (D : RationalDiskData R ρ) (B : UniformBoxForm P) (horder : B.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ScalarPieceSubdivision (preparedClockPiece P hC hopen Q),
      ∀ k, RegBox (F.piece k) ε := by
  classical
  let N := D.normalizedData hN
  obtain ⟨u, hfactor, hu⟩ := D.exists_inversePoleFamily
  have hsmall : 2 * r * (2 * ρ)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (show 0 < 2 * ρ by linarith [D.radius_positive])]
    linarith
  let D' := D.shrink hr (by linarith [D.radius_positive]) hstate
  obtain ⟨c, hc, hsum⟩ := D'.normalized_firstJet_lower_bound_of_box_order_le_one hN B horder
    u (inv_nonneg.mpr (by linarith [D.radius_positive])) hsmall hfactor hu
  obtain ⟨L, hL, hcoef⟩ := D.normalizedData_coefficients_bounded_of_poleFree hN hNbase
  obtain ⟨hK, hregular, hactual⟩ := D.normalizedData_compact_regular_of_poleFree hN hr hroom hstate
  obtain ⟨η, hη, _, _, hterminal⟩ := preparedScaledContact_terminal_subdivisions_reg N hC hopen Q E
    hL (fun v hv => hcoef v (hCD hv)) (fun x hx => (hstate x hx.1).le)
    hK hregular hactual hc (fun x hx => hsum x hx.1) hε
  obtain ⟨F, hF⟩ := D.normalized_first_order_terminal_or_contact_reg B horder hN hNbase
    hr hroom hstate hC hopen hCD hR Q E hε hη
  have hchildren (k : Fin F.count) :
      ∃ G : ScalarPieceSubdivision (F.piece k), ∀ l, RegBox (G.piece l) ε := by
    rcases hF k with ht | ⟨j, b, _hj, hb, heq⟩
    · exact ⟨identityPieceSubdivision_reg _, fun _ => ht⟩
    · rw [heq]
      apply hterminal (fun p => b * contactScale (scaledPreparedMonomials N Q j p)
        (scaledPreparedPowers N Q j : ℝ))
        (contactBaseline_definable (scaledPreparedMonomials_definable N Q j)
          (scaledPreparedPowers N Q j) b)
      intro p _
      exact mul_nonneg hb.le (Real.rpow_nonneg (abs_nonneg _) _)
  choose G hG using hchildren
  obtain ⟨H, hH⟩ := F.exists_compose_reg G
  refine ⟨H, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hH k
  rw [hk]
  exact hG j l

#print axioms RationalDiskData.normalized_first_order_terminal_subdivision_reg

end Hilbert16.ScalarSubdivision
