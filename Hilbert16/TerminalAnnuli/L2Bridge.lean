import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsAdmit
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.L2Admit
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2Sign
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Admission of nearby actual passages in the bounded-slope regime

An actual slope near a separated center keeps the sign and the half-margin
rates, so its passage arguments are admitted by any room whose amplitude and
parameter balls contain the endpoint data. The spec is linked to the center
data by field equalities, so no unfolding of the spec constructor is needed.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Nearby actual passages are admitted. -/
theorem l2_args_mem_domain (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (hA0c : A0c ≠ 0)
    (hksign : (kap : ℝ) = 1 ∨ (kap : ℝ) = -1)
    (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |((N.profiles.statePower j : ℚ) : ℝ)| ≤ βmax)
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (hDκ : D.κ = kap)
    (hDlower : D.lower = m)
    (M : MixedRoom D.spec)
    (ord : Space N.factor.ordinaryCount) (A0 : ℝ) (χ : Space N.profiles.count)
    (θL vL θR : ℝ) (hL : θL < θR)
    (hnear : |A0 - A0c| < |A0c|)
    (hδ : |A0 - A0c| < m / (2 * βmax))
    (hslope : |A0| < M.maxSlope)
    (hE : ∀ i, |χ (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL + (D.β (D.σ (.inl i)) : ℝ) * vL)| < M.amp)
    (hH : ∀ i, |χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * θR + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A0 * (θR - θL)))| < M.amp)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ) ord A0 : Space (N.factor.ordinaryCount + 1)) -
      D.parameterCenter‖ < M.pSlack) :
    argsFrom D ord A0 χ θL vL θR ∈ M.domain := by
  have hsign := sign_preserved (kap : ℝ) hksign A0c A0 hA0c hkap hnear
  have hA0 : A0 ≠ 0 := hsign.2.2
  have hκ'D : (D.κ : ℝ) * A0 = |A0| := by rw [hDκ]; exact hsign.1
  have hrate := fun j => l2_rate_nearby C N A0c A0 m βmax hm hβmax hβ hsep hδ j
  have hleft : ∀ i, D.lower / 2 <
      -((D.a (D.σ (.inl i)) : ℝ) + (D.β (D.σ (.inl i)) : ℝ) * A0) := by
    intro i
    have hneg : l2Rate C N A0c (D.σ (.inl i)) < 0 := by
      rw [hDσ]
      exact (l2LeftSet_mem C N A0c _).mp (partitionEquiv_inl _ i)
    have hcon := (hrate (D.σ (.inl i))).2.1 hneg
    have eA : ((D.a (D.σ (.inl i)) : ℚ) : ℝ) =
        ((C.sign * N.profiles.clockPower (D.σ (.inl i)) : ℚ) : ℝ) := by
      rw [hDa]
    have eB : ((D.β (D.σ (.inl i)) : ℚ) : ℝ) =
        ((N.profiles.statePower (D.σ (.inl i)) : ℚ) : ℝ) := by
      rw [hDβ]
    rw [hDlower, eA, eB]
    linarith
  have hright : ∀ i, D.lower / 2 <
      ((D.a (D.σ (.inr i)) : ℝ) + (D.β (D.σ (.inr i)) : ℝ) * A0) := by
    intro i
    have hnn : 0 ≤ l2Rate C N A0c (D.σ (.inr i)) := by
      rw [hDσ]
      by_contra hlt
      push_neg at hlt
      exact partitionEquiv_inr _ i ((l2LeftSet_mem C N A0c _).mpr hlt)
    have hcon := (hrate (D.σ (.inr i))).2.2 hnn
    have eA : ((D.a (D.σ (.inr i)) : ℚ) : ℝ) =
        ((C.sign * N.profiles.clockPower (D.σ (.inr i)) : ℚ) : ℝ) := by
      rw [hDa]
    have eB : ((D.β (D.σ (.inr i)) : ℚ) : ℝ) =
        ((N.profiles.statePower (D.σ (.inr i)) : ℚ) : ℝ) := by
      rw [hDβ]
    rw [hDlower, eA, eB]
    linarith
  exact argsFrom_mem_domain D M ord A0 χ θL vL θR hL hκ'D hA0 hslope
    hleft hright hE hH hη

#print axioms l2_args_mem_domain

end Hilbert16.TerminalAnnuli
