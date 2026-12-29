import Hilbert16.BoxKernels.ShortFactorRoom
/-!
# Factor arguments under a uniform coordinate drift

Ordinary factor coordinates stay fixed. If the profile block and the chart
state each move by at most the factor radius, the whole factor argument
remains in the doubled ball on which the factor field is defined.
Source: 09-subdivision.tex:69–76,384–401 and 10-terminal.tex:158–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric
open scoped Topology

/-- Changing the profile and the chart state by at most `δ` changes every
factor-argument coordinate by at most `δ`. -/
theorem factor_argument_drift_le {a r : ℕ} (f : ScalarFactor a r) (p : Space a)
    (X0 X1 : Space r) (z0 z1 δ : ℝ) (hδ : 0 ≤ δ)
    (hX : ∀ j, |X1 j - X0 j| ≤ δ) (hz : |z1 - z0| ≤ δ) :
    ∀ j, |f.arguments p X1 z1 j - f.arguments p X0 z0 j| ≤ δ := by
  intro j
  unfold ScalarFactor.arguments
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc]
    simpa [Fin.snoc_last] using hz
  · simp_rw [castSucc_eq_castAdd_one i]
    rw [Fin.append_left, Fin.append_left]
    refine Fin.addCases ?_ ?_ i
    · intro q
      rw [Fin.append_left, Fin.append_left]
      simpa [sub_self, abs_zero] using hδ
    · intro q
      rw [Fin.append_right, Fin.append_right]
      exact hX q

end Hilbert16.BoxKernels
