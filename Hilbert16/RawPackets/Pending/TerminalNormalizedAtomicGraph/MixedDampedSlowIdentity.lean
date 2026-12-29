import Hilbert16.Blueprint.Controls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
/-! # Exact original mixed fields with an independent damping clock -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem mixed_damped_left_profiles (S : MixedSpec) (hdamp : S.damped = true)
    (L W t : ℝ) (e : Space S.left.count) :
    mixedProfiles S.left L W t e = fun j => e j * Real.exp (-(S.left.intercept j : ℝ) * L * t) := by
  funext j
  simp only [mixedProfiles, MixedRateList.rate, ((S.damped_rates hdamp).1 j).1,
    Rat.cast_zero, zero_mul, add_zero]

theorem mixed_damped_right_profiles (S : MixedSpec) (hdamp : S.damped = true)
    (L W t : ℝ) (d : Space S.right.count) :
    mixedProfiles S.right L W t d = fun j => d j * Real.exp (-(S.right.intercept j : ℝ) * L * t) := by
  funext j
  simp only [mixedProfiles, MixedRateList.rate, ((S.damped_rates hdamp).2 j).1,
    Rat.cast_zero, zero_mul, add_zero]

end Hilbert16.RawPackets
