import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StateTranslation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Rational field identities under centered state bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem centeredStateBinPiece_coordinate (P : ScalarIdentityPiece A) (center δ : ℝ)
    (x : Space (a + 2)) :
    (centeredStateBinPiece P center δ).coordinate x =
      ((P.coordinate x).1, (P.coordinate x).2 - center) :=
  stateTranslationPiece_coordinate (stateBinPiece P center δ) center x

theorem centeredStateBinPiece_clockBasePoint (P : ScalarIdentityPiece A) (center δ : ℝ)
    (x : Space (a + 2)) :
    clockBasePoint (centeredStateBinPiece P center δ) x = clockBasePoint P x := by
  rw [clockBasePoint_eq, centeredStateBinPiece_coordinate, clockBasePoint_eq]

theorem centeredStateBinPiece_scalar_at (P : ScalarIdentityPiece A) (center δ : ℝ)
    (x : Space (a + 2)) :
    (centeredStateBinPiece P center δ).scalar (fun l => x (Fin.castAdd 2 l))
        ((centeredStateBinPiece P center δ).coordinate x) =
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) := by
  rw [centeredStateBinPiece_coordinate]
  unfold centeredStateBinPiece
  rw [stateTranslationPiece_scalar]
  change P.scalar _ ((P.coordinate x).1, (P.coordinate x).2 - center + center) = _
  rw [sub_add_cancel, Prod.mk.eta]

/-- Recentring preserves the actual rational scalar identity, replacing
both polynomials by their translations on the same clock base.
Source: 09-subdivision.tex:276–289. -/
theorem centeredStateBinPiece_rational_at (P : ScalarIdentityPiece A)
    (N D : Space (a + 1) → Polynomial ℝ)
    (hrat : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (N (clockBasePoint P x)).eval (P.coordinate x).2 /
          (D (clockBasePoint P x)).eval (P.coordinate x).2)
    (center δ : ℝ) (x : Space (a + 2))
    (hx : x ∈ (centeredStateBinPiece P center δ).region) :
    let B := centeredStateBinPiece P center δ
    B.scalar (fun l => x (Fin.castAdd 2 l)) (B.coordinate x) =
      (translatedPolynomial (N (clockBasePoint B x)) center 1).eval (B.coordinate x).2 /
        (translatedPolynomial (D (clockBasePoint B x)) center 1).eval (B.coordinate x).2 := by
  dsimp only
  rw [centeredStateBinPiece_scalar_at, centeredStateBinPiece_clockBasePoint,
    centeredStateBinPiece_coordinate]
  simp only [eval_translatedPolynomial, one_mul, add_sub_cancel]
  exact hrat x hx.1

#print axioms centeredStateBinPiece_rational_at

end Hilbert16.ScalarSubdivision
