import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# Straightened profiles of small profiles

The straightened profiles of original profiles below `ε` are below
`ε e^{2πDβmax}`, and so are the logarithmic profiles of the straightened
state.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} {T : L3Setup k r S0}

theorem straighten_le {ε : ℝ} (hs : T.PathSmall ε) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (X : Space r) (hX : ∀ j, |X j| < ε)
    (j : Fin r) :
    ‖T.straighten (complexify ord) (complexify X) j‖ ≤ ε * Real.exp (T.βmax * (2 * π * T.D)) := by
  have hsh := shift_norm hs ord hord X hX
  have hβnn := T.βmax_nonneg
  simp only [straighten, norm_mul, complexify, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖Complex.exp ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
      (Fin.append (complexify ord) (slowRestrict S0 (complexify X))))‖ ≤
      Real.exp (T.βmax * (2 * π * T.D)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc ((T.β j : ℂ) * stateShift T.F S0 T.D T.Ws _).re ≤
          ‖(T.β j : ℂ) * stateShift T.F S0 T.D T.Ws
            (Fin.append (complexify ord) (slowRestrict S0 (complexify X)))‖ :=
          Complex.re_le_norm _
      _ = |T.β j| * ‖stateShift T.F S0 T.D T.Ws
            (Fin.append (complexify ord) (slowRestrict S0 (complexify X)))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ T.βmax * (2 * π * T.D) := mul_le_mul (T.β_le j) hsh (norm_nonneg _) hβnn
  exact mul_le_mul (hX j).le he (norm_nonneg _) hs.pos.le

/-- The profiles of the straightened state are below `ε e^{2πDβmax}`. -/
theorem straight_traj_le {ε : ℝ} (hs : T.PathSmall ε) (aq βq : Fin r → ℚ)
    (hβq : ∀ j, (βq j : ℝ) = T.β j) (ha0 : ∀ j ∈ S0, aq j = 0) (ord : Space k)
    (hord : complexify ord ∈ ball T.o0 (T.δ / 2)) (χ : Space r) (θ v : ℝ)
    (hX : ∀ j, |logTrajProfiles aq βq χ θ v j| < ε) (j : Fin r) :
    |logTrajProfiles aq βq χ θ (T.straightState ord χ v) j| ≤
      ε * Real.exp (T.βmax * (2 * π * T.D)) := by
  have hst := T.straighten_traj aq βq hβq ha0 ord hord χ θ v (slow_half hs _ hX)
  have h := straighten_le hs ord hord _ hX j
  rw [← hst] at h
  simpa [complexify, Complex.norm_real, Real.norm_eq_abs] using h

#print axioms straight_traj_le

end L3Setup

end Hilbert16.TerminalAnnuli
