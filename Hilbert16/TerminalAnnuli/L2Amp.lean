import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L2Bridge
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Endpoint amplitudes are actual profile values in the logarithmic regime

With the oriented clock `θ = σₛ log τ` and `v = log u`, the letter amplitude
`χ exp(a θ + β v)` with `a = σₛ α` unfolds to the actual profile
`c τ^α u^β`, since `σₛ² = 1`. Hence it is below `ε` at every region point.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The atlas sign squares to one. -/
theorem atlas_sign_sq (C : LogChartAtlas P) : (C.sign : ℝ) * (C.sign : ℝ) = 1 := by
  rcases C.sign_cases with h | h <;> simp [h]

/-- Letter amplitudes are actual profile values. -/
theorem l2_left_amp_eq (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (p : Space a) (τ u : ℝ) (hτ : 0 < τ) (hu : 0 < u)
    (j : Fin N.profiles.count) :
    annulusChi N p j *
      Real.exp (((C.sign * N.profiles.clockPower j : ℚ) : ℝ) * ((C.sign : ℝ) * Real.log τ) +
        ((N.profiles.statePower j : ℚ) : ℝ) * Real.log u) =
      N.profiles.value p τ u j := by
  have hsq := atlas_sign_sq C
  rw [profiles_value_eq_exp N.profiles p τ u hτ hu j]
  simp only [annulusChi]
  congr 1
  congr 1
  have e1 : ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) * ((C.sign : ℝ) * Real.log τ) =
      ((N.profiles.clockPower j : ℚ) : ℝ) * Real.log τ * ((C.sign : ℝ) * (C.sign : ℝ)) := by
    push_cast
    ring
  rw [e1, hsq, mul_one]

/-- Letter amplitudes at region points are below `ε`. -/
theorem l2_left_amp_lt (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (x : Space (a + 2)) (hx : x ∈ P.region) (j : Fin N.profiles.count) :
    |annulusChi N (fun i => x (Fin.castAdd 2 i)) j *
      Real.exp (((C.sign * N.profiles.clockPower j : ℚ) : ℝ) *
        ((C.sign : ℝ) * Real.log (P.coordinate x).1) +
        ((N.profiles.statePower j : ℚ) : ℝ) * Real.log (P.coordinate x).2)| < ε := by
  have hτ : 0 < (P.coordinate x).1 := P.positive_clock _ hx
  have hu : 0 < (P.coordinate x).2 := N.positive_state _ hx
  rw [l2_left_amp_eq C N _ _ _ hτ hu j]
  have hb := N.bounds _ hx
  simp only [append_castAdd_param] at hb
  exact hb.1 j

#print axioms l2_left_amp_eq
#print axioms l2_left_amp_lt

end Hilbert16.TerminalAnnuli
