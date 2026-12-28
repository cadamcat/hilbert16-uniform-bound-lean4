import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2Admit
import Hilbert16.TerminalAnnuli.L2Displacement
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Trimmed end amplitudes via one-sided decay

Left profiles decay forward from the left end and right profiles backward
from the right end near a separated center. The one-sided lemmas halve the
rate for the smallness perturbation, so after trims of length `Δ` both sit
below `B₀·exp(-(m/4)Δ)`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Finset Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Trimmed left amplitudes. -/
theorem l2_trimmed_left_le (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (p : Space a) (W Fv : ℝ → ℝ) (ε₀ B₀ : ℝ)
    (θa θb Δ : ℝ)
    (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A0 * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀)
    (hsmall : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2)
    (hend : ∀ j ∈ l2LeftSet C N A0c,
      |clockProfiles
        (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
        (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
        (annulusChi N p) W θa j| ≤ B₀)
    (hΔ : 0 < Δ) (hlen : θa + Δ ≤ θb)
    (j : Fin N.profiles.count) (hj : j ∈ l2LeftSet C N A0c) :
    |clockProfiles
      (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
      (annulusChi N p) W (θa + Δ) j| ≤ B₀ * Real.exp (-(m / 4) * Δ) := by
  have hrate := l2_rate_nearby C N A0c A0 m βmax hm hβmax hβ hsep hδ j
  have hneg : l2Rate C N A0c j < 0 := (l2LeftSet_mem C N A0c j).mp hj
  have hρ : ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
      ((N.profiles.statePower j : ℚ) : ℝ) * A0 ≤ -(m / 2) :=
    le_of_lt ((hrate.2.1 hneg))
  have hsmallj : |(((N.profiles.statePower j : ℚ)) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2 :=
    hsmall j
  have hdec := left_decay_sub
    (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
    (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
    (annulusChi N p) W Fv A0 (m / 2) ε₀ θa θb hW hF j hρ hsmallj
    (le_refl θa) (by linarith) hlen
  have hlen' : (θa + Δ) - θa = Δ := by ring
  rw [hlen'] at hdec
  have heq : ((m / 2) / 2 : ℝ) = m / 4 := by ring
  rw [heq] at hdec
  have hexp : 0 ≤ Real.exp (-(m / 4) * Δ) := (Real.exp_pos _).le
  have hfin : |clockProfiles
      (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
      (annulusChi N p) W θa j| * Real.exp (-(m / 4) * Δ) ≤
      B₀ * Real.exp (-(m / 4) * Δ) :=
    mul_le_mul_of_nonneg_right (hend j hj) hexp
  exact le_trans hdec hfin

/-- Trimmed right amplitudes. -/
theorem l2_trimmed_right_le (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (p : Space a) (W Fv : ℝ → ℝ) (ε₀ B₀ : ℝ)
    (θa θb Δ : ℝ)
    (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A0 * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀)
    (hsmall : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2)
    (hend : ∀ j ∉ l2LeftSet C N A0c,
      |clockProfiles
        (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
        (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
        (annulusChi N p) W θb j| ≤ B₀)
    (hΔ : 0 < Δ) (hlen : θa ≤ θb - Δ)
    (j : Fin N.profiles.count) (hj : j ∉ l2LeftSet C N A0c) :
    |clockProfiles
      (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
      (annulusChi N p) W (θb - Δ) j| ≤ B₀ * Real.exp (-(m / 4) * Δ) := by
  have hrate := l2_rate_nearby C N A0c A0 m βmax hm hβmax hβ hsep hδ j
  have hnn : 0 ≤ l2Rate C N A0c j := by
    by_contra hlt
    have hlt' : l2Rate C N A0c j < 0 := lt_of_not_ge hlt
    exact hj ((l2LeftSet_mem C N A0c j).mpr hlt')
  have hρ : m / 2 ≤ ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
      ((N.profiles.statePower j : ℚ) : ℝ) * A0 :=
    le_of_lt ((hrate.2.2 hnn))
  have hsmallj : |(((N.profiles.statePower j : ℚ)) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2 :=
    hsmall j
  have hdec := right_decay_sub
    (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
    (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
    (annulusChi N p) W Fv A0 (m / 2) ε₀ θa θb hW hF j hρ hsmallj
    hlen (by linarith) (le_refl θb)
  have hlen' : θb - (θb - Δ) = Δ := by ring
  rw [hlen'] at hdec
  have heq : ((m / 2) / 2 : ℝ) = m / 4 := by ring
  rw [heq] at hdec
  have hexp : 0 ≤ Real.exp (-(m / 4) * Δ) := (Real.exp_pos _).le
  have hfin : |clockProfiles
      (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
      (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
      (annulusChi N p) W θb j| * Real.exp (-(m / 4) * Δ) ≤
      B₀ * Real.exp (-(m / 4) * Δ) :=
    mul_le_mul_of_nonneg_right (hend j hj) hexp
  exact le_trans hdec hfin

#print axioms l2_trimmed_left_le
#print axioms l2_trimmed_right_le

end Hilbert16.TerminalAnnuli
