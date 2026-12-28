import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # Analytic fast segments about the original limiting additive input -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The full original forcing has an ordinary analytic fast flow at inverse
clock zero. Its reference contracts the actual limiting input, for either
orientation. Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_fixed_fast_time_flow (S : AdditiveASpec) (A : ℝ) (hA : 0 ≤ A)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M v : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hprofile : ‖slowRealActionProfiles (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (slowActionParameter η χ δ M) 0 0)‖ < S.profileRadius) :
    ∃ (U : Set ((ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ))
      (Φ : ((ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ) × ℝ → ℝ),
      IsOpen U ∧ ((0, slowActionParameter η χ δ M), v) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ w ∈ U, Φ (w, 0) = w.2) ∧
      (∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (w.1, t, Φ (w, t)) ∈ additiveAActionFastDomain S A ∧
        HasDerivAt (fun s => Φ (w, s))
          (additiveAActionFastField S A (w.1, t, Φ (w, t))) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (((0, slowActionParameter η χ δ M), v), t) = v * Real.exp (-A * t) := by
  let z : ℝ → ℝ := fun t => v * Real.exp (-A * t)
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((0, slowActionParameter η χ δ M), t, z t) ∈ additiveAActionFastDomain S A :=
    additiveAActionFastDomain_reference S A hA η χ δ M v hδ hM hv hη hprofile t ht
  have hderiv (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (additiveAActionFastField S A
        ((0, slowActionParameter η χ δ M), t, z t)) t := by
    have hd := (((hasDerivAt_id t).const_mul (-A)).exp).const_mul v
    convert hd using 1 <;> dsimp [z, additiveAActionFastField] <;> ring
  obtain ⟨U, r, Φ, hopen, hcontains, hr, hanalytic, hinitial, hode, href⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (additiveAActionFastDomain_open S A)
      (additiveAActionFastField_analytic S A) (0, slowActionParameter η χ δ M) z hroom hderiv
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-r) (1 + r) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨U, Φ, hopen, ?_, hanalytic.mono (Set.prod_mono le_rfl hsub), hinitial,
    fun w hw t ht => hode w hw t (hsub ht), ?_⟩
  · simpa [z] using hcontains
  · intro t ht
    simpa [z] using href t ht

end Hilbert16.RawPackets
