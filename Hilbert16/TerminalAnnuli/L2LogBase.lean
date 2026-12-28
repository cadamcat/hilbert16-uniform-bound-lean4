import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.L2LogArgs
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Letter-base admission from passage admission

At an actual letter point, chart membership (from atlas coverage) plus
passage admission (from the rate/sign/amplitude/parameter bridge) give
membership in the letter base. The catalog assembly supplies the bridge
conclusion per cell.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Actual letter points with admitted passages lie in the letter base. -/
theorem l2_logbase_mem (C : LogChartAtlas P) (i j : Fin C.count)
    {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M : MixedRoom D.spec)
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r)
    (V : PolynomialVectorField) (e : Space 4)
    (θL vL θR : ℝ)
    (hΘL : lΘL i (Fin.append (logLetterParam C ord A₀ χ V) e) = θL)
    (hΥL : lΥL i (Fin.append (logLetterParam C ord A₀ χ V) e) = vL)
    (hΘR : lΘR j (Fin.append (logLetterParam C ord A₀ χ V) e) = θR)
    (hchartL : leftPt (Fin.append (logLetterParam C ord A₀ χ V) e) ∈ C.domain i)
    (hchartR : rightPt (Fin.append (logLetterParam C ord A₀ χ V) e) ∈ C.domain j)
    (hdom : argsFrom D (ord (A.parameter V)) (A₀ (A.parameter V))
      (χ (A.parameter V)) θL vL θR ∈ M.domain) :
    Fin.append (logLetterParam C ord A₀ χ V) e ∈ logBase i j D M := by
  have hargs : logArgsOf C i j D (Fin.append (logLetterParam C ord A₀ χ V) e) ∈
      M.domain := by
    rw [logArgsOf_eq_argsFrom C i j D ord A₀ χ V e θL vL θR hΘL hΥL hΘR]
    exact hdom
  exact ⟨⟨hchartL, hchartR⟩, hargs⟩

#print axioms l2_logbase_mem

end Hilbert16.TerminalAnnuli
