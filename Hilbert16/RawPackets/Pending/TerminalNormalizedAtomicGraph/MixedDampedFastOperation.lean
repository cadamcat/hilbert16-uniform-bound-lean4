import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.TerminalModels.StableCoordinates
/-! # Bounded analytic initial operations for mixed damping -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def mixedDampedFastArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : Space (mixedDampedParameterCount S + 1 + 1) :=
  (stableLayout (mixedDampedParameterCount S)).symm
    ((C.layout x).2.1⁻¹, K.input x, mixedDampedSlowParameters C x)

theorem mixedDampedFastArguments_parameters {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) :
    stableFastTimeParameters (mixedDampedParameterCount S) (mixedDampedFastArguments C x) =
      (((C.layout x).2.1⁻¹, mixedDampedSlowParameters C x), K.input x) := by
  simp [stableFastTimeParameters, mixedDampedFastArguments]

/-- One fixed fast segment is a bounded analytic operation with the
actual old input and all slow coefficients kept independent. Its exact
old-state identity is proved before using any residual graph tie.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:846–945,973–1029. -/
theorem mixed_damped_fixed_fast_operation {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (D : ℝ) (hD : 0 ≤ D) (L : ℝ) (hL : 0 ≤ L)
    (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
    (v : ℝ) (hv : |v| < S.stateRadius) (he : ‖e‖ < S.profileRadius)
    (hd : ‖d‖ < S.profileRadius) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1),
      op.center = (stableLayout (mixedDampedParameterCount S)).symm
        (0, v, mixedDampedParameter S L e d η) ∧
      op.value op.center = v * Real.exp (-D) ∧
      ∀ x ∈ K.domain, D ≤ (C.layout x).2.1 →
        mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
        op.value (mixedDampedFastArguments C x) = K.solution x (D / (C.layout x).2.1) := by
  obtain ⟨U, Φ, hopen, hcontains, hanalytic, hinitial, hode, href⟩ :=
    mixed_damped_fixed_fast_flow S hdamp D hD L hL e d η v hv he hd hη
  let f := fun w : (ℝ × Space (mixedDampedParameterCount S)) × ℝ => Φ (w, 1)
  have hf : AnalyticOnNhd ℝ f U := fun w hw =>
    (hanalytic (w, 1) ⟨hw, by norm_num⟩).comp
      (f := fun y : (ℝ × Space (mixedDampedParameterCount S)) × ℝ => (y, (1 : ℝ)))
      (analyticAt_id.prod analyticAt_const)
  let point := (stableLayout (mixedDampedParameterCount S)).symm
    (0, v, mixedDampedParameter S L e d η)
  let domain := stableFastTimeParameters (mixedDampedParameterCount S) ⁻¹' U
  have hparams : Continuous (stableFastTimeParameters (mixedDampedParameterCount S)) :=
    continuous_iff_continuousAt.mpr fun x => (stableFastTimeParameters_analytic _ x).continuousAt
  have hdomain : IsOpen domain := hopen.preimage hparams
  have hpoint : point ∈ domain := by
    simpa [domain, point, stableFastTimeParameters] using hcontains
  have hvalue : AnalyticOnNhd ℝ (fun x => f (stableFastTimeParameters (mixedDampedParameterCount S) x)) domain :=
    fun x hx => (hf _ hx).comp (stableFastTimeParameters_analytic _ x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hdomain point hpoint
  let op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1) := {
    center := point
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := fun x => f (stableFastTimeParameters (mixedDampedParameterCount S) x)
    analytic := hvalue.mono fun x hx => hball (Metric.ball_subset_ball (by linarith) hx) }
  refine ⟨op, rfl, ?_, ?_⟩
  · simpa [op, point, stableFastTimeParameters, f] using href 1 (by norm_num)
  · intro x hx hDW harg
    have hu : mixedDampedFastArguments C x ∈ domain :=
      hball (Metric.ball_subset_ball (by dsimp [op] at harg ⊢; linarith) harg)
    change f (stableFastTimeParameters _ (mixedDampedFastArguments C x)) = _
    rw [mixedDampedFastArguments_parameters]
    apply mixed_damped_fast_flow_original_identity C hdamp D hD U Φ hinitial hode x hx hDW
    simpa only [domain, Set.mem_preimage, mixedDampedFastArguments_parameters] using hu

end Hilbert16.RawPackets
