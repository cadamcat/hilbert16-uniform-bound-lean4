import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PoleFreeTerminalCuts
import Hilbert16.RegularSubdivision.Box.PreparedScaledTerminalContact
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PoleFreeDiskNormalization
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Complete terminal or contact subdivisions of first-order rational boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Every nonzero rational box of order at most one has a complete finite
terminal-or-contact subdivision. All terminal rooms are fixed before the
profile tolerance, and the full coefficient monomial contact cover uses
the same preparation. Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_first_order_terminal_or_contact_reg
    (D : RationalDiskData R ρ) (B : UniformBoxForm P) (horder : B.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let N := D.normalizedData hN
    let T := preparedClockPiece P hC hopen Q
    ∃ S : ScalarPieceSubdivision T, ∀ k,
      RegBox (S.piece k) ε ∨
      ∃ j c, scaledPreparedPowers N Q j ≠ 0 ∧ 0 < c ∧
        S.piece k = pureTimeContactPiece T (scaledPreparedMonomials_definable N Q j)
          (scaledPreparedPowers N Q j) c η := by
  obtain ⟨δ, hδ, _, S, _, _, _, hcover, F, hF⟩ :=
    D.normalized_box_terminal_cut_of_poleFree_reg B horder hN hNbase hr hroom hstate
      hC hopen hCD hR Q E hε
  obtain ⟨L, hL, hb⟩ := D.normalizedData_coefficients_bounded_of_poleFree hN hNbase
  exact preparedScaledTerminal_or_contact_of_cut_reg (D.normalizedData hN) hC hopen Q
    hL (fun v hv k => hb v (hCD hv) k) hδ hη S hcover F hF

#print axioms RationalDiskData.normalized_first_order_terminal_or_contact_reg

end Hilbert16.ScalarSubdivision
