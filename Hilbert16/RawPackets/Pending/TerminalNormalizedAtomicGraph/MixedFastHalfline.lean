import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FastHalflineLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # One original mixed fast trajectory on the whole initial half-line -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original selected inputs and working room construct compatible
limits on EVERY fixed initial fast interval. They glue on the SAME
sequence, retaining the strict old working-state margin throughout the
half-line. No new small field or source radius is assumed.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_bounded_W_fast_halfline {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    ∃ (r : ℝ) (z : ℝ → ℝ), 0 < r ∧ r < S.stateRadius ∧
      (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r) ∧
      z 0 = (C.layout limit).2.2.2.2.1-S.stateCenter ∧ ContinuousOn z (Ici 0) ∧
      (∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (mixedInitialFastField C N W limit u (z u)) (Ici 0) u) ∧
      (∀ u ∈ Ici (0 : ℝ), |z u| ≤ r) ∧
      ∀ u ∈ Ici (0 : ℝ), Tendsto
        (fun n => K.solution (sequence n) ((N.clock (C.layout (sequence n)).1)⁻¹*u)-S.stateCenter)
        atTop (𝓝 (z u)) := by
  obtain ⟨ρ,r,hρ,hρS,hr,hrS,hworking⟩ := working
  have hstate : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r :=
    fun x hx t ht => (hworking x hx t ht).2.2
  obtain ⟨_,rates⟩ := mixed_bounded_W_actual_rates C sequence admitted large W finite
  obtain ⟨z,hcont,hd,hs,hc⟩ := scalar_fast_halfline_limit
    (fun n u => K.solution (sequence n) ((N.clock (C.layout (sequence n)).1)⁻¹*u)-S.stateCenter)
    (mixedInitialFastField C N W limit) r (by
      intro A hA
      obtain ⟨w,hw,hwd,hws,hwc⟩ := mixed_initial_strip_trajectory C N sequence admitted limit converges
        large W finite r hr hrS hstate A hA
      refine ⟨w,?_,hws,?_⟩
      · intro s ht
        have hd := hwd s ht
        rw [mixedInitialStripLimit_field C N rates W A s (w s) limit] at hd
        exact hd
      · intro s ht
        simpa only [div_eq_mul_inv,mul_left_comm,mul_assoc] using hwc s ht)
  obtain ⟨_,_,_,_,_,hinput,_⟩ := mixed_bounded_W_original_limits C sequence admitted limit converges W finite
  have hi : Tendsto (fun n => K.solution (sequence n) ((N.clock (C.layout (sequence n)).1)⁻¹*0)-S.stateCenter)
      atTop (𝓝 ((C.layout limit).2.2.2.2.1-S.stateCenter)) := by
    simpa only [mul_zero,fun n => K.solution_initial (sequence n) (admitted n)] using
      hinput.sub_const S.stateCenter
  have hz := tendsto_nhds_unique (hc 0 (by simp)) hi
  exact ⟨r,z,hr,hrS,hstate,hz,hcont,hd,hs,hc⟩

end Hilbert16.RawPackets
