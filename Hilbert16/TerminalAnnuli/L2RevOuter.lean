import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Amp
import Hilbert16.TerminalAnnuli.L2ReverseFields
import Hilbert16.TerminalAnnuli.L2ReverseRates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Backward outer amplitudes mirror forward profiles

In the reversed clock the outer (right-end) amplitude unfolds, via double
sign cancellation, to the actual profile at the right region point, hence
below `ε`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Backward outer amplitudes are actual right profiles. -/
theorem l2_rev_outer_amp_lt (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ)
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (xR : Space (a + 2)) (hxR : xR ∈ P.region)
    (θR vR : ℝ)
    (hθR : θR = (C.sign : ℝ) * Real.log (P.coordinate xR).1)
    (hvR : vR = Real.log (P.coordinate xR).2)
    (i : Fin (rightCount (l2LeftSet C N A0c))) :
    |annulusChi N (fun i => xR (Fin.castAdd 2 i)) (D.reverse.σ (.inl i)) *
      Real.exp ((D.reverse.a (D.reverse.σ (.inl i)) : ℝ) * (-θR) +
        ((D.reverse.β (D.reverse.σ (.inl i)) : ℝ) * vR))| < ε := by
  have eidx : D.reverse.σ (.inl i) = D.σ (Sum.inr i) := by
    rw [reverse_σ, hDσ]
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]
  have h := l2_left_amp_lt C N xR hxR (D.σ (Sum.inr i))
  rw [eidx]
  have eA : (D.reverse.a (D.σ (Sum.inr i)) : ℝ) * (-θR) =
      ((C.sign * N.profiles.clockPower (D.σ (Sum.inr i)) : ℚ) : ℝ) * θR := by
    have e1 : (D.reverse.a (D.σ (Sum.inr i)) : ℝ) =
        -((D.a (D.σ (Sum.inr i)) : ℝ)) := by
      rw [reverse_a]
      push_cast
      ring
    rw [e1]
    have e2 : ((D.a (D.σ (Sum.inr i)) : ℚ) : ℝ) =
        ((C.sign * N.profiles.clockPower (D.σ (Sum.inr i)) : ℚ) : ℝ) := by
      rw [hDa]
    rw [e2]
    ring
  have eB : ((D.reverse.β (D.σ (Sum.inr i)) : ℚ) : ℝ) * vR =
      (((N.profiles.statePower (D.σ (Sum.inr i)) : ℚ)) : ℝ) * vR := by
    have e1 : ((D.reverse.β (D.σ (Sum.inr i)) : ℚ) : ℝ) =
        ((D.β (D.σ (Sum.inr i)) : ℚ) : ℝ) := by
      rw [reverse_β]
    rw [e1]
    have e2 : ((D.β (D.σ (Sum.inr i)) : ℚ) : ℝ) =
        ((N.profiles.statePower (D.σ (Sum.inr i)) : ℚ) : ℝ) := by
      rw [hDβ]
    rw [e2]
  rw [eA, eB, hθR, hvR]
  exact h

#print axioms l2_rev_outer_amp_lt

end Hilbert16.TerminalAnnuli
