import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExponentialTailLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastFieldBounds
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastHalfline
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # An actual old-state center before the mixed one-rate source choice -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original fast half-line has an endpoint with a strict OLD state
margin. At every fixed cut the bounded-clock gauge converges to its
actual displacement from that endpoint, before any source radius is chosen.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_bounded_W_fast_center {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    ∃ (r : ℝ) (z : ℝ → ℝ) (v M : ℝ), 0 < r ∧ r < S.stateRadius ∧
      (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r) ∧
      z 0 = (C.layout limit).2.2.2.2.1-S.stateCenter ∧
      (∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (mixedInitialFastField C N W limit u (z u)) (Ici 0) u) ∧
      (∀ u ∈ Ici (0 : ℝ), |z u| ≤ r) ∧
      Tendsto z atTop (𝓝 v) ∧ |v| ≤ r ∧ 0 ≤ M ∧
      (∀ u ∈ Ici (0 : ℝ), |z u-v| ≤ M*Real.exp (-u)) ∧
      |(v+S.stateCenter)-S.stateCenter| < S.stateRadius ∧
      ∀ A : ℝ, 0 ≤ A → Tendsto
        (fun n => mixedIntegerGaugeTrajectory C (v+S.stateCenter) (sequence n)
          (A/N.clock (C.layout (sequence n)).1)) atTop (𝓝 (z A-v)) := by
  obtain ⟨r,z,hr,hrS,hworking,hz,hcont,hd,hs,hc⟩ := mixed_bounded_W_fast_halfline C N working
    sequence admitted limit converges large W finite
  obtain ⟨M,hM,hb⟩ := mixed_initial_fast_exponential_bound C N sequence admitted limit converges
    large W finite r hr hrS
  obtain ⟨v,hv,hvs,htail⟩ := scalar_exponential_tail_limit z
    (fun u => mixedInitialFastField C N W limit u (z u)) M r hM hd hs
    (fun u hu => hb u hu (z u) (hs u hu))
  refine ⟨r,z,v,M,hr,hrS,hworking,hz,hd,hs,hv,hvs,hM,htail,?_,?_⟩
  · simpa only [add_sub_cancel_right] using hvs.trans_lt hrS
  · intro A hA
    have hstate : Tendsto (fun n => K.solution (sequence n) (A/N.clock (C.layout (sequence n)).1))
        atTop (𝓝 (z A+S.stateCenter)) := by
      simpa only [sub_add_cancel,div_eq_mul_inv,mul_comm] using (hc A hA).add_const S.stateCenter
    have hshift := (layer_middle_clock_and_shift_limits _ (N.clock_large _ large) A).2
    have he : Tendsto (fun n => if S.damped then
        Real.exp ((C.layout (sequence n)).2.1*(A/N.clock (C.layout (sequence n)).1)) else 1)
        atTop (𝓝 (1 : ℝ)) := by
      cases h : S.damped
      · simpa only [h,Bool.false_eq_true,ite_false] using (tendsto_const_nhds (x := (1 : ℝ)))
      · simpa only [h,ite_true,mul_zero,Real.exp_zero] using (finite.mul hshift).rexp
    simpa only [mixedIntegerGaugeTrajectory,one_mul,add_sub_add_right_eq_sub] using
      (he.mul hstate).sub_const (v+S.stateCenter)

end Hilbert16.RawPackets
