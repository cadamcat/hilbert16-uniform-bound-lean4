import Mathlib.Analysis.ODE.Gronwall
import Hilbert16.TerminalAnnuli.ScalarExistence
/-! # Closed state bounds for a limiting scalar trajectory

A bounded Lipschitz extension constructs the limiting trajectory. The
original uniform state bound passes to it by the approximate-trajectory
estimate. Source: 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.TerminalAnnuli
open scoped Topology NNReal

/-- A uniformly approximating family with convergent inputs supplies an
actual full-interval reference solution inside its original closed tube. -/
theorem bounded_scalar_reference (f : ℝ → ℝ → ℝ) (L K : ℝ≥0)
    (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Icc (-1 : ℝ) 2))
    (hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |f t v| ≤ L)
    (y d : ℕ → ℝ → ℝ) (v c r : ℝ)
    (hder : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (y n) (d n t) t)
    (hinput : Tendsto (fun n => y n 0) atTop (𝓝 v))
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, dist (d n t) (f t (y n t)) ≤ ε)
    (htube : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, |y n t - c| ≤ r) :
    ∃ z : ℝ → ℝ, z 0 = v ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f t (z t)) t ∧ |z t - c| ≤ r := by
  obtain ⟨z, hz0, hz⟩ := exists_scalar_solution_on_unit_interval f L K
    (fun t _ => hLip t) hcont hbound v
  refine ⟨z, hz0, fun t ht => ⟨hz t ht, ?_⟩⟩
  have hb (ε : ℝ) (hε : 0 < ε) : |z t - c| ≤ r + gronwallBound ε K ε t := by
    have hi : ∀ᶠ n in atTop, dist (y n 0) v < ε :=
      hinput.eventually (Metric.ball_mem_nhds v hε)
    obtain ⟨n, hn, hni, hnt⟩ := (happrox ε hε |>.and (hi.and htube)).exists
    have hdist := dist_le_of_approx_trajectories_ODE hLip
      (HasDerivAt.continuousOn (hder n))
      (fun u hu => (hder n u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => hn u (Ico_subset_Icc_self hu))
      (HasDerivAt.continuousOn hz)
      (fun u hu => (hz u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (εg := 0) (fun _ _ => by simp) (δ := ε) (by simpa only [hz0] using hni.le)
      t ht
    have hd : |z t - y n t| ≤ gronwallBound ε K ε t := by
      simpa only [add_zero, sub_zero, Real.dist_eq, abs_sub_comm] using hdist
    calc
      |z t - c| ≤ |z t - y n t| + |y n t - c| := abs_sub_le _ _ _
      _ ≤ gronwallBound ε K ε t + r := add_le_add hd (hnt t ht)
      _ = r + gronwallBound ε K ε t := add_comm _ _
  have hc : Continuous (fun ε : ℝ => r + gronwallBound ε K ε t) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have hlim : Tendsto (fun ε : ℝ => r + gronwallBound ε K ε t)
      (𝓝[>] 0) (𝓝 r) := by
    simpa only [gronwallBound_ε0_δ0, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hb ε hε

end Hilbert16.RawPackets.AdditiveBActionNormalization
