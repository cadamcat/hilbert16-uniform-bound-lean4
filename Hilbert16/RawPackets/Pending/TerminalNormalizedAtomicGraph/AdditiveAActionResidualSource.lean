import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # Actual stable action sources fixed before an initial fast cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The residual source retains the full old action forcing, with an
independent ordinary shift and all slow coordinates independent. -/
theorem additiveAActionResidualField_real {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ t v : ℝ)
    (hx : complexify (stableSlowArgument (stableResidualParameter ξ θ) t v) ∈ B.field.domain) :
    B.field.realValue (stableSlowArgument (stableResidualParameter ξ θ) t v) =
      (1 - θ) * slowRealActionForcing (additiveAActionReverse S)
        (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S)
        (stableSlowArgument ξ (θ + (1 - θ) * t) v) := by
  have hsource := B.source_domain hx
  change stableResidualArgument (complexify (stableSlowArgument (stableResidualParameter ξ θ) t v)) ∈
    b.field.domain at hsource
  rw [stableResidualArgument_complexify, stableResidualArgument_real_slow] at hsource
  rw [B.real_field ξ θ t v hx]
  change (1 - θ) * b.field.realValue (stableSlowArgument ξ (θ + (1 - θ) * t) v) = _
  rw [b.realValue _ hsource]

/-- The independent residual damping equals the rescaled old damping.
The tie to a particular fast cut is used only later on the physical graph.
Source: 10-terminal.tex:333–347,890–945. -/
theorem additiveAActionResidualField_normalized {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M T θ t v : ℝ)
    (hx : complexify (stableSlowArgument (stableResidualParameter (slowActionParameter η χ δ M) θ) t v) ∈
      B.field.domain) :
    (1 - θ) * additiveAActionIndependentField S
      (actionParameter η χ δ M T, θ + (1 - θ) * t, fun _ => v) 0 =
      -((1 - θ) * T) * v + B.field.realValue
        (stableSlowArgument (stableResidualParameter (slowActionParameter η χ δ M) θ) t v) := by
  rw [additiveAActionResidualField_real b B _ θ t v hx, additiveAActionIndependentField_forcing]
  ring

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- Original independent admission, the retained working room and the
selected finite clock ratio construct an actual source-backed residual
stable kernel. The source and its canonical library are fixed BEFORE every
fast cut; no zero-amplitude baseline or source service is assumed.
Source: 10-terminal.tex:333–347,530–555,890–945,973–1029;
11-counting.tex:724–778. -/
theorem additiveA_action_residual_source_exists
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ p : ℝ × Space S.slow.count × ℝ × Space S.ordinaryDimension,
        p ∈ additiveAActionNonclockBox C ∧
        Tendsto (fun n => (C.layout (sequence (σ n))).2.2) atTop (𝓝 p) ∧
        ∃ b : AdditiveAActionStableField S (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)),
          ∃ B : StableResidualField b.spec (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)),
            ∃ Q : StableResidualSource B,
              Tendsto (fun n => additiveAActionSlowParameters C (sequence (σ n))) atTop
                (𝓝 (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1))) ∧
              ∀ A : ℝ,
                Tendsto (fun n => additiveAActionLength C (sequence (σ n)) - A) atTop atTop ∧
                Tendsto (fun n => stableResidualParameter
                  (additiveAActionSlowParameters C (sequence (σ n)))
                  (A / additiveAActionLength C (sequence (σ n)))) atTop
                  (𝓝 (stableResidualParameter (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)) 0)) := by
  obtain ⟨σ, hσ, p, hp, hδ, hη, hM, htuple, hslow, hT⟩ :=
    additiveA_selected_action_parameters C sequence admitted large ratio hratio
  obtain ⟨b⟩ := additiveA_action_stable_field_exists C working (fun n => sequence (σ n))
    (fun n => admitted (σ n)) p.2.2.2 p.2.1 p.1 (ratio - 1) hδ hM hη hslow
  obtain ⟨B⟩ := stable_residual_field_exists b.spec (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1))
    (by
      change ‖slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1) -
        slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1)‖ < b.radius
      simpa only [sub_self, norm_zero] using b.radius_positive)
  obtain ⟨Q⟩ := stable_residual_source_exists B
  refine ⟨σ, hσ, p, hp, htuple, b, B, Q, hslow, ?_⟩
  intro A
  have hshift : Tendsto (fun n => A / additiveAActionLength C (sequence (σ n))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := A)).mul (tendsto_inv_atTop_zero.comp hT)
  exact ⟨by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-A) hT,
    stableResidualParameter_tendsto hslow hshift⟩

end Hilbert16.RawPackets
