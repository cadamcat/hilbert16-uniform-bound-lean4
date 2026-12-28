import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripProfiles
/-! # Actual opposite-layer limits on fixed mixed endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Positive-length layers disappear at the opposite endpoint, while
zero-length layers retain their NONZERO finite-clock profiles.
Source: 08-mixed.tex:18–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixedFiniteProfiles_large_length_limit (R : MixedRateList) (ha : ∀ j, 0 ≤ R.intercept j)
    (L W : ℕ → ℝ) (large : Tendsto L atTop atTop) (W₀ : ℝ) (finite : Tendsto W atTop (𝓝 W₀))
    (e : ℕ → Space R.count) (e₀ : Space R.count) (he : Tendsto e atTop (𝓝 e₀)) :
    Tendsto (fun n => mixedFiniteProfiles R (L n) (W n) 1 (e n)) atTop
      (𝓝 (mixedBoundedWProfiles Real.exp R W₀ 1 0 e₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hcoef := tendsto_pi_nhds.mp he j
  have hbounded : Tendsto (fun n => Real.exp (-(R.slope j : ℝ)*W n)) atTop
      (𝓝 (Real.exp (-(R.slope j : ℝ)*W₀))) :=
    ((tendsto_const_nhds (x := -(R.slope j : ℝ))).mul finite).rexp
  by_cases hp : 0 < R.intercept j
  · have hdecay : Tendsto (fun n => Real.exp (-((R.intercept j : ℝ)*L n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (by
        simpa only [mul_comm] using large.atTop_mul_const (Rat.cast_pos.mpr hp))
    have h := (hcoef.mul hdecay).mul hbounded
    have hid (n : ℕ) : mixedFiniteProfiles R (L n) (W n) 1 (e n) j =
        (e n j*Real.exp (-((R.intercept j : ℝ)*L n)))*Real.exp (-(R.slope j : ℝ)*W n) := by
      simp only [mixedFiniteProfiles, mul_one, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simpa only [hid, mixedBoundedWProfiles, hp, ite_true, Pi.zero_apply, zero_mul, mul_zero] using h
  · have hz : R.intercept j = 0 := le_antisymm (le_of_not_gt hp) (ha j)
    simpa [mixedFiniteProfiles, mixedBoundedWProfiles, hp, hz, neg_mul] using hcoef.mul hbounded

/-- The old opposite profile is a division-free profile at the remaining
clocks L-A*D and W*(1-A/q).
Source: 10-terminal.tex:890–945,973–1029. -/
theorem MixedChargeNormalization.opposite_profile {S : MixedSpec} (N : MixedChargeNormalization S)
    (R : MixedRateList) (A L W : ℝ) (e : Space R.count) (hL : L ≠ 0) :
    mixedProfiles R L W (1-A/N.clock L) e =
      mixedFiniteProfiles R (L-A*(N.scale : ℝ)) (W*(1-A/N.clock L)) 1 e := by
  rw [mixedProfiles_eq_finite R L W _ e hL]
  have hscale := N.strip_length A L hL
  ext j
  simp only [mixedFiniteProfiles, mul_one]
  congr 2
  linear_combination (R.intercept j : ℝ)*hscale

theorem MixedChargeNormalization.opposite_profile_limit {S : MixedSpec} (N : MixedChargeNormalization S)
    (R : MixedRateList) (ha : ∀ j, 0 ≤ R.intercept j) (A : ℝ)
    (L W : ℕ → ℝ) (nonzero : ∀ n, L n ≠ 0) (large : Tendsto L atTop atTop)
    (W₀ : ℝ) (finite : Tendsto W atTop (𝓝 W₀)) (e : ℕ → Space R.count)
    (e₀ : Space R.count) (he : Tendsto e atTop (𝓝 e₀)) :
    Tendsto (fun n => mixedProfiles R (L n) (W n) (1-A/N.clock (L n)) (e n)) atTop
      (𝓝 (mixedBoundedWProfiles Real.exp R W₀ 1 0 e₀)) := by
  have hclock := (layer_middle_clock_and_shift_limits _ (N.clock_large L large) A).2
  have hW : Tendsto (fun n => W n*(1-A/N.clock (L n))) atTop (𝓝 W₀) := by
    simpa using finite.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hclock)
  have hL : Tendsto (fun n => L n-A*(N.scale : ℝ)) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(A*(N.scale : ℝ))) large
  simpa only [fun n => N.opposite_profile R A (L n) (W n) (e n) (nonzero n)] using
    mixedFiniteProfiles_large_length_limit R ha _ _ hL W₀ hW e e₀ he

end Hilbert16.RawPackets
