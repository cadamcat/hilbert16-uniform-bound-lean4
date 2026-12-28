import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2Admit
import Hilbert16.TerminalAnnuli.L2Bridge
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Displacement of nearby actual passages at half margin

At an actual slope within `m/(2βmax)` of a separated center, every profile
rate keeps its side above `m/2`. Hence the generic two-sided displacement
bound applies with rate `m/2` and the center's left set.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Finset Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Displacement of a nearby passage from its drift. -/
theorem l2_displacement_le (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |((N.profiles.statePower j : ℚ) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (p : Space a) (W Fv : ℝ → ℝ) (K ε₀ : ℝ) (hK : 0 ≤ K)
    (θa θb : ℝ)
    (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A0 * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀)
    (hFK : ∀ ϑ ∈ Icc θa θb,
      |Fv ϑ - 1| ≤ K * ‖clockProfiles
        (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
        (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
        (annulusChi N p) W ϑ‖)
    (hsmall : ∀ j, |((N.profiles.statePower j : ℚ) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2)
    {s t : ℝ} (hs : θa ≤ s) (hst : s ≤ t) (ht : t ≤ θb) :
    |W t - W s - A0 * (t - s)| ≤ |A0| * K *
      ((∑ j ∈ l2LeftSet C N A0c,
          |clockProfiles
            (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
            (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
            (annulusChi N p) W s j|) +
        (∑ j ∈ (l2LeftSet C N A0c)ᶜ,
          |clockProfiles
            (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
            (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
            (annulusChi N p) W t j|)) * (2 / (m / 2)) := by
  have hm2 : 0 < m / 2 := by linarith
  have hrate := fun j => l2_rate_nearby C N A0c A0 m βmax hm hβmax hβ hsep hδ j
  have hρL : ∀ j ∈ l2LeftSet C N A0c,
      ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
        ((N.profiles.statePower j : ℚ) : ℝ) * A0 ≤ -(m / 2) := by
    intro j hj
    have hneg : l2Rate C N A0c j < 0 := (l2LeftSet_mem C N A0c j).mp hj
    exact le_of_lt ((hrate j).2.1 hneg)
  have hρR : ∀ j ∉ l2LeftSet C N A0c,
      m / 2 ≤ ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) +
        ((N.profiles.statePower j : ℚ) : ℝ) * A0 := by
    intro j hj
    have hnn : 0 ≤ l2Rate C N A0c j := by
      by_contra hlt
      have hlt' : l2Rate C N A0c j < 0 := lt_of_not_ge hlt
      exact hj ((l2LeftSet_mem C N A0c j).mpr hlt')
    exact le_of_lt ((hrate j).2.2 hnn)
  exact displacement_sub
    (fun j => ((C.sign * N.profiles.clockPower j : ℚ) : ℝ))
    (fun j => ((N.profiles.statePower j : ℚ) : ℝ))
    (annulusChi N p) W Fv A0 (m / 2) ε₀ K θa θb (l2LeftSet C N A0c)
    hm2 hK hW hF hFK hρL hρR hsmall hs hst ht

#print axioms l2_displacement_le

end Hilbert16.TerminalAnnuli
