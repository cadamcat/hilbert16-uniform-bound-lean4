import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CenteredRationalBins
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalPolynomialDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact rational disks on constant recentered state bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem translatedPolynomial_one_ne_zero {N : Polynomial ℝ} (hN : N ≠ 0) (c : ℝ) :
    translatedPolynomial N c 1 ≠ 0 := by
  intro h
  apply hN
  apply Polynomial.funext
  intro z
  have he := congrArg (fun Q : Polynomial ℝ => Q.eval (z - c)) h
  simpa only [eval_translatedPolynomial, one_mul, add_comm c (z - c), sub_add_cancel,
    Polynomial.eval_zero] using he

/-- Recentring a physical bin translates both exact polynomials and keeps
their degree bounds, with no moving-center derivative term.
Source: 09-subdivision.tex:345–347. -/
def RationalScalarData.centeredBin (R : RationalScalarData P M q) (c δ : ℝ) :
    RationalScalarData (centeredStateBinPiece P c δ) M q where
  numerator v := translatedPolynomial (R.numerator v) c 1
  denominator v := translatedPolynomial (R.denominator v) c 1
  numerator_degree v := (natDegree_translatedPolynomial_le _ _ _).trans (R.numerator_degree v)
  denominator_degree v := (natDegree_translatedPolynomial_le _ _ _).trans (R.denominator_degree v)
  denominator_nonzero x hx := by
    rw [centeredStateBinPiece_clockBasePoint, centeredStateBinPiece_coordinate,
      eval_translatedPolynomial, one_mul]
    simpa only [add_comm c ((P.coordinate x).2 - c), sub_add_cancel] using
      R.denominator_nonzero x hx.1
  actual := centeredStateBinPiece_rational_at P R.numerator R.denominator R.actual c δ

theorem RationalScalarData.centeredBin_definable (R : RationalScalarData P M q)
    {U : Set (Space (a + 1))} (hU : GloballySubanalytic U) (hR : R.DefinableOn U)
    (c δ : ℝ) : (R.centeredBin c δ).DefinableOn U := by
  have hc : Preparation.GloballySubanalyticOn U (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn hU (MvPolynomial.C c)
  have h1 : Preparation.GloballySubanalyticOn U (fun _ => (1 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hU (MvPolynomial.C (1 : ℝ))
  exact ⟨translatedPolynomial_definable hU hR.1 (fun v _ => R.numerator_degree v) hc h1,
    translatedPolynomial_definable hU hR.2 (fun v _ => R.denominator_degree v) hc h1⟩

theorem RationalScalarData.centeredBin_numerator_ne (R : RationalScalarData P M q)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0) (c δ : ℝ)
    {x : Space (a + 2)} (hx : x ∈ (centeredStateBinPiece P c δ).region) :
    (R.centeredBin c δ).numerator (clockBasePoint (centeredStateBinPiece P c δ) x) ≠ 0 := by
  change translatedPolynomial (R.numerator _) c 1 ≠ 0
  rw [centeredStateBinPiece_clockBasePoint]
  exact translatedPolynomial_one_ne_zero (hN x hx.1) c

namespace RationalDiskData

variable {R : RationalScalarData P M q} {ρ : ℝ}

/-- The translated larger disk stays in the old pole-free disk, while the
physical state lies in the independently specified smaller bin.
Source: 09-subdivision.tex:345–347,365–379. -/
def centeredBin (D : RationalDiskData R ρ) (c δ : ℝ) {r : ℝ}
    (hr : 0 < r) (hδ : δ ≤ r) (hroom : |c| + 2 * r ≤ 2 * ρ) :
    RationalDiskData (R.centeredBin c δ) r where
  base := D.base
  base_definable := D.base_definable
  base_actual x hx := by
    rw [centeredStateBinPiece_clockBasePoint]
    exact D.base_actual x hx.1
  radius_positive := hr
  state_small x hx := (centeredStateBinPiece_state_small P c δ hx).trans_le hδ
  denominator_regular v hv z hz := by
    change (translatedPolynomial (R.denominator v) c 1).eval₂ Complex.ofRealHom z ≠ 0
    rw [eval₂_translatedPolynomial, Complex.ofReal_one, one_mul]
    apply D.denominator_regular v hv
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc
      ‖(c : ℂ) + z‖ ≤ |c| + ‖z‖ := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (c : ℂ) z
      _ < |c| + 2 * r := by linarith
      _ ≤ 2 * ρ := hroom

end RationalDiskData

#print axioms translatedPolynomial_one_ne_zero
#print axioms RationalScalarData.centeredBin
#print axioms RationalScalarData.centeredBin_definable
#print axioms RationalScalarData.centeredBin_numerator_ne
#print axioms RationalDiskData.centeredBin

end Hilbert16.ScalarSubdivision
