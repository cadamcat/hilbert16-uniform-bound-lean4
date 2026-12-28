import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.TerminalModels.StableRealField
/-! # Exact original mixed fields with an independent damping clock -/

set_option autoImplicit false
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

/-- The exact mixed homogeneous generator remains the independent W;
only L, the original amplitudes and field parameters enter the slow
forcing. This identity precedes every fast-time or residual graph tie.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,1085–1105. -/
theorem MixedDampedSlowField.original_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    {center : Space (mixedDampedParameterCount S)} (b : MixedDampedSlowField S center)
    (x : Space a) (hx : x ∈ K.domain) (t z : ℝ) (hstate : (x, t, z) ∈ K.stateDomain)
    (hslow : complexify (stableSlowArgument (mixedDampedSlowParameters C x) t z) ∈ b.field.domain) :
    K.field (x, t, z) = -(C.layout x).2.1 * z +
      b.field.realValue (stableSlowArgument (mixedDampedSlowParameters C x) t z) := by
  rw [C.field_identity x t z hstate hx, hdamp, if_pos rfl, b.realValue _ hslow,
    mixed_damped_left_profiles S hdamp, mixed_damped_right_profiles S hdamp]
  simp only [mixedDampedSlowParameters, stableSlowArgument, mixedDampedLength_slow,
    mixedDampedSourceArgument_slow]
  rfl

end Hilbert16.RawPackets
