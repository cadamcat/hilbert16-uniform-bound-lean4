import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.TerminalAnnuli.L2Sep
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Nearby-slope rates for the bounded-slope logarithmic regime

At a center with `m ≤ |ρⱼ(A₀ᶜ)|` for all profiles, any nearby slope `A₀`
with `|A₀ − A₀ᶜ| < m / (2 βmax)` keeps every rate on the same side and above
`m / 2`. The partition at the center therefore stays valid at `A₀`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Rates at a nearby slope stay separated and keep their side. -/
theorem l2_rate_nearby (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c A0 : ℝ) (m βmax : ℝ) (hm : 0 < m) (hβmax : 0 < βmax)
    (hβ : ∀ j, |((N.profiles.statePower j : ℚ) : ℝ)| ≤ βmax)
    (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (hδ : |A0 - A0c| < m / (2 * βmax))
    (j : Fin N.profiles.count) :
    m / 2 < |((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
      ((N.profiles.statePower j : ℚ) : ℝ) * A0| ∧
    (l2Rate C N A0c j < 0 →
      ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
        ((N.profiles.statePower j : ℚ) : ℝ) * A0 < -(m / 2)) ∧
    (0 ≤ l2Rate C N A0c j →
      m / 2 < ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
        ((N.profiles.statePower j : ℚ) : ℝ) * A0) := by
  have hpert : |(((N.profiles.statePower j : ℚ) : ℝ) * A0 -
      ((N.profiles.statePower j : ℚ) : ℝ) * A0c)| < m / 2 := by
    rw [← mul_sub, abs_mul]
    have hle : |((N.profiles.statePower j : ℚ) : ℝ)| * |A0 - A0c|
        ≤ βmax * |A0 - A0c| :=
      mul_le_mul_of_nonneg_right (hβ j) (abs_nonneg _)
    have hlt : βmax * |A0 - A0c| < βmax * (m / (2 * βmax)) :=
      mul_lt_mul_of_pos_left hδ hβmax
    have h1 : |((N.profiles.statePower j : ℚ) : ℝ)| * |A0 - A0c|
        < βmax * (m / (2 * βmax)) :=
      lt_of_le_of_lt hle hlt
    have h2 : βmax * (m / (2 * βmax)) = m / 2 := by field_simp
    rw [h2] at h1
    exact h1
  have hsepj := hsep j
  show m / 2 < |_ + _| ∧ _
  set ρc := l2Rate C N A0c j with hρc
  set ρ := ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
    ((N.profiles.statePower j : ℚ) : ℝ) * A0 with hρdef
  have hρc_eq : ρc = ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
      ((N.profiles.statePower j : ℚ) : ℝ) * A0c := rfl
  have heq : ρ - ρc = ((N.profiles.statePower j : ℚ) : ℝ) * A0 -
      ((N.profiles.statePower j : ℚ) : ℝ) * A0c := by
    rw [hρdef, hρc_eq]; ring
  have hdiff : |ρ - ρc| < m / 2 := by rw [heq]; exact hpert
  have htri : |ρc| ≤ |ρ| + |ρ - ρc| := by
    have h : ‖ρc‖ ≤ ‖ρ‖ + ‖ρc - ρ‖ := by
      have h0 := norm_add_le (ρ) (ρc - ρ)
      simpa using h0
    simp only [Real.norm_eq_abs] at h
    rw [show ρc - ρ = -(ρ - ρc) by ring, abs_neg] at h
    exact h
  have habs : m / 2 < |ρ| := by linarith
  refine ⟨habs, ?_, ?_⟩
  · intro hneg
    have hρc_neg : ρc < 0 := hneg
    have hρ_lt : ρ < ρc + m / 2 := by
      have hmem := abs_lt.mp hdiff
      linarith
    have hm_le : m ≤ -ρc := by
      have hρc_abs : |ρc| = -ρc := abs_of_neg hρc_neg
      rw [hρc_abs] at hsepj
      exact hsepj
    linarith
  · intro hnn
    have hρ_gt : ρc - m / 2 < ρ := by
      have hmem := abs_lt.mp hdiff
      linarith
    have hm_le : m ≤ ρc := by
      have hρc_abs : |ρc| = ρc := abs_of_nonneg hnn
      rw [hρc_abs] at hsepj
      exact hsepj
    linarith

#print axioms l2_rate_nearby

end Hilbert16.TerminalAnnuli
