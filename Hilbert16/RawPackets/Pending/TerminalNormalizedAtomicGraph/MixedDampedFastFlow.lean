import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
/-! # Analytic fixed fast-time flows at bounded mixed length -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- The initial fast flow is analytic in inverse damping and all original
slow coefficients near their actual limits. Its limiting flow contracts
within the original state disk.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:973–1029. -/
theorem mixed_damped_fixed_fast_flow (S : MixedSpec) (hdamp : S.damped = true)
    (D : ℝ) (hD : 0 ≤ D) (L : ℝ) (hL : 0 ≤ L)
    (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
    (v : ℝ) (hv : |v| < S.stateRadius) (he : ‖e‖ < S.profileRadius)
    (hd : ‖d‖ < S.profileRadius) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ (U : Set ((ℝ × Space (mixedDampedParameterCount S)) × ℝ))
      (Φ : ((ℝ × Space (mixedDampedParameterCount S)) × ℝ) × ℝ → ℝ),
      IsOpen U ∧ ((0, mixedDampedParameter S L e d η), v) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ w ∈ U, Φ (w, 0) = w.2) ∧
      (∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (w.1, t, Φ (w, t)) ∈ mixedDampedFastDomain S D ∧
        HasDerivAt (fun s => Φ (w, s)) (mixedDampedFastField S D (w.1, t, Φ (w, t))) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (((0, mixedDampedParameter S L e d η), v), t) = v * Real.exp (-D * t) := by
  let ξ := mixedDampedParameter S L e d η
  let z : ℝ → ℝ := fun t => v * Real.exp (-D * t)
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((0, ξ), t, z t) ∈ mixedDampedFastDomain S D :=
    mixedDampedFastDomain_reference S hdamp D hD L hL e d η v hv he hd hη t ht
  have hderiv (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (mixedDampedFastField S D ((0, ξ), t, z t)) t := by
    have hz := (((hasDerivAt_id t).const_mul (-D)).exp).const_mul v
    convert hz using 1 <;> dsimp [z, mixedDampedFastField] <;> ring
  obtain ⟨U, δ, Φ, hopen, hcontains, hδ, hanalytic, hinitial, hode, hreference⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (mixedDampedFastDomain_open S D)
      (mixedDampedFastField_analytic S D) (0, ξ) z hroom hderiv
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨U, Φ, hopen, ?_, hanalytic.mono (Set.prod_mono le_rfl hsub), hinitial,
    fun w hw t ht => hode w hw t (hsub ht), ?_⟩
  · simpa [z, ξ] using hcontains
  · intro t ht
    simpa [z, ξ] using hreference t ht

end Hilbert16.RawPackets
