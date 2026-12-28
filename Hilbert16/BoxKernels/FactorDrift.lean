import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ArgumentDrift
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

/-- A profile and chart state that stay within `δ ≤ radius` of an initial
factor read remain in the doubled factor ball. -/
theorem factor_argument_path_mem_double_ball {a r : ℕ} (f : ScalarFactor a r)
    (p : Space a) (X : ℝ → Space r) (Z : ℝ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hroom : δ ≤ f.radius)
    (hinit : complexify (f.arguments p (X 0) (Z 0)) ∈ ball f.center f.radius)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, |X s j - X 0 j| ≤ δ)
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, |Z s - Z 0| ≤ δ) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      complexify (f.arguments p (X s) (Z s)) ∈ ball f.center (2 * f.radius) := by
  refine coordinate_drift_mem_double_ball hδ hroom hinit ?_
  intro s hs j
  exact factor_argument_drift_le f p (X 0) (X s) (Z 0) (Z s) δ hδ (hX s hs) (hZ s hs) j

#print axioms factor_argument_drift_le
#print axioms factor_argument_path_mem_double_ball

end Hilbert16.BoxKernels
