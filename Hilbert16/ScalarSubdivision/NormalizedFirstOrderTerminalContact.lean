import Hilbert16.ScalarSubdivision.PoleFreeTerminalCuts
import Hilbert16.ScalarSubdivision.PreparedScaledTerminalContact
/-! # Complete terminal or contact subdivisions of first-order rational boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Every nonzero rational box of order at most one has a complete finite
terminal-or-contact subdivision. All terminal rooms are fixed before the
profile tolerance, and the full coefficient monomial contact cover uses
the same preparation. Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_first_order_terminal_or_contact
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
      Nonempty (TerminalBoxForm (S.piece k) ε) ∨
      ∃ j c, scaledPreparedPowers N Q j ≠ 0 ∧ 0 < c ∧
        S.piece k = pureTimeContactPiece T (scaledPreparedMonomials_definable N Q j)
          (scaledPreparedPowers N Q j) c η := by
  obtain ⟨δ, hδ, _, S, _, _, _, hcover, F, hF⟩ :=
    D.normalized_box_terminal_cut_of_poleFree B horder hN hNbase hr hroom hstate
      hC hopen hCD hR Q E hε
  obtain ⟨L, hL, hb⟩ := D.normalizedData_coefficients_bounded_of_poleFree hN hNbase
  exact preparedScaledTerminal_or_contact_of_cut (D.normalizedData hN) hC hopen Q
    hL (fun v hv k => hb v (hCD hv) k) hδ hη S hcover F hF

end Hilbert16.ScalarSubdivision
