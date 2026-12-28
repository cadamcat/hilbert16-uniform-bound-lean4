import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Amp
import Hilbert16.TerminalAnnuli.L2Bridge
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Forward amplitude bounds from actual profiles

The bridge's left amplitude hypothesis at an actual left endpoint is the
actual profile there, hence below `ε`, hence below any room amplitude
covering `ε`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Left amplitudes at actual endpoints are covered by rooms covering `ε`. -/
theorem l2_fwd_amp_lt (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    {nL nR : ℕ} (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (xL : Space (a + 2)) (hxL : xL ∈ P.region)
    (θL vL : ℝ)
    (hθL : θL = (C.sign : ℝ) * Real.log (P.coordinate xL).1)
    (hvL : vL = Real.log (P.coordinate xL).2)
    (Mamp : ℝ) (hcap : ε ≤ Mamp)
    (i : Fin nL) :
    |annulusChi N (fun i => xL (Fin.castAdd 2 i)) (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL +
        (D.β (D.σ (.inl i)) : ℝ) * vL)| < Mamp := by
  have hprof : |annulusChi N (fun i => xL (Fin.castAdd 2 i)) (D.σ (.inl i)) *
      Real.exp (((C.sign * N.profiles.clockPower (D.σ (.inl i)) : ℚ) : ℝ) * θL +
        (((N.profiles.statePower (D.σ (.inl i)) : ℚ)) : ℝ) * vL)| < ε := by
    have h := l2_left_amp_lt C N xL hxL (D.σ (.inl i))
    rw [hθL, hvL]
    exact h
  have eA : ((D.a (D.σ (.inl i)) : ℚ) : ℝ) =
      ((C.sign * N.profiles.clockPower (D.σ (.inl i)) : ℚ) : ℝ) := by
    rw [hDa]
  have eB : ((D.β (D.σ (.inl i)) : ℚ) : ℝ) =
      ((N.profiles.statePower (D.σ (.inl i)) : ℚ) : ℝ) := by
    rw [hDβ]
  rw [eA, eB]
  exact lt_of_lt_of_le hprof hcap

#print axioms l2_fwd_amp_lt

end Hilbert16.TerminalAnnuli
