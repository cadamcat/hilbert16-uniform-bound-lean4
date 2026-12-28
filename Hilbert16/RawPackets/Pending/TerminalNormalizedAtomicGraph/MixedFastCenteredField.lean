import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Actual bounded-clock gauge rooms at the limiting old fast state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedFastCenteredFieldData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (sequence : ℕ → Space a) (limit : Space a) (W : ℝ) : Prop :=
  ∃ (r : ℝ) (z : ℝ → ℝ) (v M : ℝ), 0 < r ∧ r < S.stateRadius ∧
    (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t-S.stateCenter| ≤ r) ∧
    z 0 = (C.layout limit).2.2.2.2.1-S.stateCenter ∧
    (∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (mixedInitialFastField C N W limit u (z u)) (Ici 0) u) ∧
    (∀ u ∈ Ici (0 : ℝ), |z u| ≤ r) ∧
    Tendsto z atTop (𝓝 v) ∧ |v| ≤ r ∧ 0 ≤ M ∧
    (∀ u ∈ Ici (0 : ℝ), |z u-v| ≤ M*Real.exp (-u)) ∧
    |(v+S.stateCenter)-S.stateCenter| < S.stateRadius ∧
    (∀ A : ℝ, 0 ≤ A → Tendsto
      (fun n => mixedIntegerGaugeTrajectory C (v+S.stateCenter) (sequence n)
        (A/N.clock (C.layout (sequence n)).1)) atTop (𝓝 (z A-v))) ∧
    Nonempty (MixedBoundedWFieldRoom S (v+S.stateCenter)
      (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2))

/-- The actual original fast endpoint supplies a strict old-state center
and a new bounded gauge room at that SAME center. The integer charge scale
is retained. This construction precedes every numerical source and cut.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_bounded_W_fast_centered_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    MixedFastCenteredFieldData C N sequence limit W := by
  obtain ⟨r,z,v,M,hr,hrS,hworking,hz,hd,hs,hv,hvs,hM,htail,hstate,hgauge⟩ :=
    mixed_bounded_W_fast_center C N working sequence admitted limit converges large W finite
  obtain ⟨_,rates⟩ := mixed_bounded_W_actual_rates C sequence admitted large W finite
  obtain ⟨hW,_,he,hd₀,hη,_,_⟩ := mixed_bounded_W_original_limits C sequence admitted limit converges W finite
  exact ⟨r,z,v,M,hr,hrS,hworking,hz,hd,hs,hv,hvs,hM,htail,hstate,hgauge,
    mixed_bounded_W_field_room_exists S rates (v+S.stateCenter) W hW _ _ _ he hd₀ hη hstate⟩

end Hilbert16.RawPackets
