import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # The same undamped mixed field at its actual state and parameter centers -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem mixed_recentered_state_room (S : MixedSpec) (v : ℝ)
    (hv : |v-S.stateCenter| < S.stateRadius) (z : ℂ)
    (hz : ‖z-(v : ℂ)‖ < (S.stateRadius-|v-S.stateCenter|)/2) :
    ‖z-(S.stateCenter : ℂ)‖ < S.stateRadius := by
  have hb : ‖(v : ℂ)-(S.stateCenter : ℂ)‖ = |v-S.stateCenter| := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht : ‖z-(S.stateCenter : ℂ)‖ ≤ ‖z-(v : ℂ)‖+|v-S.stateCenter| := by
    simpa only [sub_add_sub_cancel,hb] using norm_add_le (z-(v : ℂ))
      ((v : ℂ)-(S.stateCenter : ℂ))
  linarith

/-- The field, rate lists and independent arguments remain literal. Its
actual slope, smaller state disk and ordinary parameter disk are fixed
before the numerical source and cut.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:973–1029. -/
abbrev mixedUndampedRecenteredSpec (S : MixedSpec) (r : ℝ) (rates : MixedUndampedSlopeData S r)
    (v : ℝ) (hv : |v-S.stateCenter| < S.stateRadius)
    (η₀ : Space S.ordinaryDimension) (slack : ℝ) (hslack : slack < S.parameterRadius)
    (hη₀ : ‖η₀-S.parameterCenter‖ ≤ slack) : MixedSpec :=
  { S with
    damped := false
    slopeLimit := r
    slopeLimit_nonnegative := rates.nonnegative
    fastLower := S.fastLower/2
    fastLower_positive := half_pos S.fastLower_positive
    damped_rates := by simp
    positive_limit_rates := fun _ hp => rates.positive hp
    zero_limit_rates := fun _ hz => rates.zero hz
    fast_rates := rates.fast
    stateCenter := v
    damped_center := by simp
    stateRadius := (S.stateRadius-|v-S.stateCenter|)/2
    stateRadius_positive := by linarith
    parameterCenter := η₀
    parameterRadius := (S.parameterRadius-slack)/2
    parameterRadius_positive := by linarith
    larger_room := fun E H z η hE hH hz hη =>
      S.larger_room E H z η hE hH (mixed_recentered_state_room S v hv z hz)
        (mixed_recentered_parameter_room S η₀ slack hslack hη₀ η hη)
    fast_vanishing := fun E H z η hE hH hz hη he hh =>
      S.fast_vanishing E H z η hE hH (mixed_recentered_state_room S v hv z hz)
        (mixed_recentered_parameter_room S η₀ slack hslack hη₀ η hη) he hh }

end Hilbert16.RawPackets
