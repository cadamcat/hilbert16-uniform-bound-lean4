import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.NormalizedBoxTerminalCut
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleFreeDiskNormalization
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Terminal small-profile cuts without supplied inverse-pole factors -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Every retained nonzero rational box of order at most one has the
small-profile terminal subdivision after whole-base normalization.
The larger pole-free disk supplies the compact coefficient family and
all inverse-pole bounds. Source: 09-subdivision.tex:355–401. -/
theorem RationalDiskData.normalized_box_terminal_cut_of_poleFree_reg
    (D : RationalDiskData R ρ) (T : UniformBoxForm P) (horder : T.order ≤ 1)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ P.region, |(P.coordinate x).2| < r)
    {C : Set (Space (a + 1))} (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C}) (hCD : C ⊆ D.base)
    (hR : R.DefinableOn C)
    (Q : PreparedFamily C (D.normalizedData hN).preparationData) (E : RealComplexStrongUnits Q.unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ S : ScalarIdentityPiece A,
      S.region ⊆ preparedClockRegion P C ∧
      S.coordinate = (preparedClockPiece P hC hopen Q).coordinate ∧
      S.scalar = (preparedClockPiece P hC hopen Q).scalar ∧
      (∀ x ∈ preparedClockRegion P C,
        ‖(preparedScaledProfiles (D.normalizedData hN) Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ → x ∈ S.region) ∧
      ∃ F : ScalarPieceSubdivision S, ∀ j, RegBox (F.piece j) ε := by
  obtain ⟨u, hfactor, hu⟩ := D.exists_inversePoleFamily
  have hsmall : 2 * r * (2 * ρ)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (show 0 < 2 * ρ by linarith [D.radius_positive])]
    linarith
  let S := D.shrink hr (by linarith [D.radius_positive]) hstate
  exact S.normalized_box_order_le_one_terminal_cut_reg T horder hN hNbase u le_rfl
    (inv_nonneg.mpr (by linarith [D.radius_positive])) hsmall hfactor hu hC hopen hCD hR Q E hε

#print axioms RationalDiskData.normalized_box_terminal_cut_of_poleFree_reg

end Hilbert16.ScalarSubdivision
