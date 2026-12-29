import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L2Bridge
/-!
# Letter arguments are passage arguments at actual points

At an actual letter point, the letter's mixed arguments unfold to the
passage arguments with the chart values, so admission of the latter gives
admission of the former (the chart half of a letter base comes from atlas
coverage).
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Letter arguments at actual points are passage arguments. -/
theorem logArgsOf_eq_argsFrom (C : LogChartAtlas P) (i j : Fin C.count)
    {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r)
    (V : PolynomialVectorField) (e : Space 4)
    (θL vL θR : ℝ)
    (hΘL : lΘL i (Fin.append (logLetterParam C ord A₀ χ V) e) = θL)
    (hΥL : lΥL i (Fin.append (logLetterParam C ord A₀ χ V) e) = vL)
    (hΘR : lΘR j (Fin.append (logLetterParam C ord A₀ χ V) e) = θR) :
    logArgsOf C i j D (Fin.append (logLetterParam C ord A₀ χ V) e) =
      argsFrom D (ord (A.parameter V)) (A₀ (A.parameter V))
        (χ (A.parameter V)) θL vL θR := by
  unfold logArgsOf argsFrom lE lH lLen
  simp only [lchi_letter, leta_letter, lA0_letter]
  rw [hΘL, hΥL, hΘR]
  rfl

end Hilbert16.TerminalAnnuli
