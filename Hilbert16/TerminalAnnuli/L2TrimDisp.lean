import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2DispBound
import Hilbert16.TerminalAnnuli.L2Displacement
import Hilbert16.TerminalAnnuli.L2EndSum
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Subinterval displacements are uniformly `O(ε)`

On any subinterval, the displacement bound's end-sums are each below `rε`
from pointwise path bounds, giving a uniform `O(ε)` bound independent of
length or position. Used for trim passages and the main kernel alike.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Finset Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Displacements on subintervals are uniformly `O(ε)`. -/
theorem l2_sub_disp_le (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hεnn : 0 ≤ ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (A0 : ℝ) (hδ : |A0 - A0c| < m / (2 * βmax))
    (p : Space a) (W Fv : ℝ → ℝ) (K ε₀ : ℝ) (hK : 0 ≤ K)
    (θa θb : ℝ)
    (hW : ∀ ϑ ∈ Icc θa θb, HasDerivAt W (A0 * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Icc θa θb, |Fv ϑ - 1| ≤ ε₀)
    (hFK : ∀ ϑ ∈ Icc θa θb,
      |Fv ϑ - 1| ≤ K * ‖clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N p) W ϑ‖)
    (hsmall : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ) * A0| * ε₀ ≤ (m / 2) / 2)
    (hEnds : ∀ ϑ ∈ Icc θa θb, ∀ j,
      |clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N p) W ϑ j| < ε)
    {s t : ℝ} (hs : θa ≤ s) (hst : s ≤ t) (ht : t ≤ θb) :
    |W t - W s - A0 * (t - s)| ≤
      |A0| * K * (2 * N.profiles.count * ε) * (2 / (m / 2)) := by
  have hdisp := l2_displacement_le C N A0c m hm hsep βmax hβmax hβ A0 hδ p W Fv
    K ε₀ hK θa θb hW hF hFK hsmall hs hst ht
  have hS1 : ∑ j ∈ l2LeftSet C N A0c,
      |clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N p) W s j| ≤ N.profiles.count * ε := by
    apply profile_end_sum_le_card _ _ ε hεnn
    intro j
    exact hEnds s ⟨hs, hst.trans ht⟩ j
  have hS2 : ∑ j ∈ (l2LeftSet C N A0c)ᶜ,
      |clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N p) W t j| ≤ N.profiles.count * ε := by
    apply profile_end_sum_le_card _ _ ε hεnn
    intro j
    exact hEnds t ⟨hs.trans hst, ht⟩ j
  have hC₀ : 0 ≤ |A0| * K := mul_nonneg (abs_nonneg _) hK
  have hC₁ : 0 ≤ 2 / (m / 2) := by positivity
  exact displacement_Oε_arith _ _ _ _ _ _ _ hC₀ hC₁ hS1 hS2 hdisp

#print axioms l2_sub_disp_le

end Hilbert16.TerminalAnnuli
