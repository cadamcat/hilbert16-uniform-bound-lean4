import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWReferenceRoom
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # Actual holomorphic forcing rooms for bounded second mixed clocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

structure MixedBoundedWFieldRoom (S : MixedSpec) (v : ℝ)
    (ξ : Space (mixedBoundedWParameterCount S)) where
  field : BoundedAnalyticField (2 + mixedBoundedWFieldCount S)
  value : field.value = mixedBoundedWValue S v
  source_domain : field.domain ⊆ mixedBoundedWDomain S v
  radius : ℝ
  radius_positive : 0 < radius
  room : ∀ (t y : ℂ) (α : ComplexSpace (mixedBoundedWFieldCount S)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < radius) →
    ‖y‖ < radius → ‖α - complexify (mixedBoundedWFieldParameter S 0 0 ξ)‖ < radius →
    complexSlowArgument α t y ∈ field.domain

theorem MixedBoundedWFieldRoom.zero {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (t y : ℂ) (α : ComplexSpace (mixedBoundedWParameterCount S)) :
    R.field.value (mixedBoundedWPack S t y 0 0 α) = 0 := by
  rw [R.value]
  exact mixedBoundedWValue_zero S v t y α

/-- The actual bounded clock, NONZERO ordinary profile copies and input
state produce one bounded holomorphic product room for the gauge field.
No fast-amplitude tie is used in its independent zero-layer identity.
Source: 10-terminal.tex:846–889,973–1029,1085–1105. -/
theorem mixed_bounded_W_field_room_exists (S : MixedSpec) (rates : MixedBoundedWRateData S)
    (v W : ℝ) (hW : 0 ≤ W) (e : Space S.left.count) (d : Space S.right.count)
    (η : Space S.ordinaryDimension) (he : ‖e‖ < S.profileRadius) (hd : ‖d‖ < S.profileRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) (hv : |v - S.stateCenter| < S.stateRadius) :
    Nonempty (MixedBoundedWFieldRoom S v (mixedBoundedWParameter S W e d η)) := by
  obtain ⟨b, ρ, hb, hsource, hρ, hroom⟩ := holomorphic_stable_room
    (mixedBoundedWFieldParameter S 0 0 (mixedBoundedWParameter S W e d η))
    (mixedBoundedWDomain S v) (mixedBoundedWDomain_open S v)
    (mixedBoundedWValue S v) (mixedBoundedWValue_analytic S v) (mixedBoundedWValue_real S v)
    (mixedBoundedWReference_room S rates v W hW e d η he hd hη hv)
  exact ⟨⟨b, hb, hsource, ρ, hρ, hroom⟩⟩

/-- Original selected mixed inputs construct the actual independent gauge
field room, with their finite W and coefficient/input limits retained.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixed_bounded_W_original_field_room {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    MixedBoundedWRateData S ∧ 0 ≤ W ∧
      Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
        (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) ∧
      Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
      Nonempty (MixedBoundedWFieldRoom S (C.layout limit).2.2.2.2.1
        (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) := by
  obtain ⟨_, rates⟩ := mixed_bounded_W_actual_rates C sequence admitted large W finite
  obtain ⟨hW, hparams, he, hd, hη, hinput, hv⟩ :=
    mixed_bounded_W_original_limits C sequence admitted limit converges W finite
  exact ⟨rates, hW, hparams, hinput, mixed_bounded_W_field_room_exists S rates _ W hW _ _ _ he hd hη hv⟩

end Hilbert16.RawPackets
