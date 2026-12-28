import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.TerminalAnnuli.L2Admit
import Hilbert16.TerminalAnnuli.L2ReverseFields
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Reverse rate separation transfer

Reversed left rates are forward right rates and reversed right rates are
forward left rates, at the same `|A₀|`. Near a separated center both keep
their sides above half the margin, giving the backward bridge its rate
hypotheses.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Reversed left rates keep the positive side. -/
theorem l2_rev_left_side (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (hDlower : D.lower = m)
    (i : Fin (rightCount (l2LeftSet C N A0c))) :
    D.reverse.lower / 2 <
      -(((D.reverse.a (D.reverse.σ (.inl i)) : ℚ) : ℝ) +
        (((D.reverse.β (D.reverse.σ (.inl i)) : ℚ)) : ℝ) * (-A0)) := by
  have hside : 0 ≤ l2Rate C N A0c (D.σ (Sum.inr i)) := by
    rw [hDσ]
    by_contra hlt
    have hlt' : l2Rate C N A0c (partitionEquiv (l2LeftSet C N A0c) (Sum.inr i)) < 0 :=
      lt_of_not_ge hlt
    exact partitionEquiv_inr _ i ((l2LeftSet_mem C N A0c _).mpr hlt')
  have hcon := (l2_rate_nearby C N A0c A0 m βmax hm hβmax hβ hsep hδ
    (D.σ (Sum.inr i))).2.2 hside
  have eidx : D.reverse.σ (.inl i) = D.σ (Sum.inr i) := by
    rw [reverse_σ, hDσ]
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]
  rw [reverse_lower, hDlower, eidx]
  simp only [reverse_a, reverse_β, hDa, hDβ, Rat.cast_neg]
  linarith

/-- Reversed right rates keep the negative side. -/
theorem l2_rev_right_side (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (hDlower : D.lower = m)
    (i : Fin (leftCount (l2LeftSet C N A0c))) :
    D.reverse.lower / 2 <
      (((D.reverse.a (D.reverse.σ (.inr i)) : ℚ) : ℝ) +
        (((D.reverse.β (D.reverse.σ (.inr i)) : ℚ)) : ℝ) * (-A0)) := by
  have hside : l2Rate C N A0c (D.σ (Sum.inl i)) < 0 := by
    rw [hDσ]
    exact (l2LeftSet_mem C N A0c _).mp (partitionEquiv_inl _ i)
  have hcon := (l2_rate_nearby C N A0c A0 m βmax hm hβmax hβ hsep hδ
    (D.σ (Sum.inl i))).2.1 hside
  have eidx : D.reverse.σ (.inr i) = D.σ (Sum.inl i) := by
    rw [reverse_σ, hDσ]
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]
  rw [reverse_lower, hDlower, eidx]
  simp only [reverse_a, reverse_β, hDa, hDβ, Rat.cast_neg]
  linarith

#print axioms l2_rev_left_side
#print axioms l2_rev_right_side

end Hilbert16.TerminalAnnuli
