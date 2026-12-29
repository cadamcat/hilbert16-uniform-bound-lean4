import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.ResonantRedo.StateDerivative
/-! # Tolerance of a monomial annulus

A smaller profile tolerance is a stronger annulus. The same analytic data
remain an annulus at every larger tolerance, and a state derivative at most
`2δ` forces the amplitude to be at most `4δ` once the factor correction is
at most one half.
Source: 09-subdivision.tex:607–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Profile bounds proved for `ε` remain valid for every larger tolerance. -/
def AnnulusForm.weaken {P : ScalarIdentityPiece A} {ε ε' : ℝ}
    (N : AnnulusForm P ε) (hε : ε ≤ ε') : AnnulusForm P ε' where
  profiles := N.profiles
  factor := N.factor
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero := N.amplitude_nonzero
  positive_state := N.positive_state
  normalized := N.normalized
  profile_only := N.profile_only
  bounds x hx := by
    rcases N.bounds x hx with ⟨hprof, hball, hcorr⟩
    exact ⟨fun j => (hprof j).trans_le hε, hball, hcorr.trans_le hε⟩
  identity := N.identity

/-- The logarithmic state derivative controls the amplitude.
Source: 09-subdivision.tex:633–650. -/
theorem linearAnnulus_amplitude_from_derivative {P : ScalarIdentityPiece A} {ε δ : ℝ}
    (N : AnnulusForm P ε) (hε : ε ≤ 1 / 2) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    |deriv (fun u => N.amplitude p * u *
        N.factor.value p (N.profiles.value p τ u) 0) z| ≤ 2 * δ →
      |N.amplitude p| ≤ 4 * δ := by
  intro p τ z hderiv
  have hHas := linearAnnulus_formula_hasDerivAt N hx
  rw [hHas.deriv] at hderiv
  exact linearAnnulus_small_amplitude N hε hx hderiv

end Hilbert16.ResonantRedo
