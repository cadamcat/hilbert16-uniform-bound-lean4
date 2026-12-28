import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # Two ordinary endpoint operations on one actual positive-slope subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- Both actual endpoint tuples have one common compact selection.
Their working trajectories construct ordinary analytic flow operations
at the new limits, including a last input outside the old admitted box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem mixed_undamped_positive_endpoint_operations
    (U : MixedUndampedPreparedSource C V limit r rates) (hr : 0 < r)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence))
    (cut : ∀ n, mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
      (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : Bool → MixedFiniteFlowOperation C,
      (∀ left, Tendsto (fun n => mixedUndampedEndpointArguments C U.cut left
        (sequence (V.subsequence (Q.subsequence (σ n))))) atTop (𝓝 (F left).operation.center)) ∧
      ∀ n left, mixedUndampedEndpointArguments C U.cut left
        (sequence (V.subsequence (Q.subsequence (σ n)))) ∈
          ball (F left).operation.center (F left).operation.radius := by
  obtain ⟨M,N,β,hβ,hβS,hdata⟩ := mixed_undamped_positive_endpoint_box U hr working Q cut
  let x := fun n => sequence (V.subsequence (Q.subsequence n))
  let point := fun n left => mixedUndampedEndpointArguments C U.cut left (x n)
  let B := C.layout.symm '' mixedFiniteParameterBox S M N C.amplitude β C.parameterSlack
  have hB : IsCompact B :=
    (mixedFiniteParameterBox_compact S M N C.amplitude β C.parameterSlack).image C.layout.symm.continuous
  let box : Set (Bool → Space a) := Set.pi univ (fun _ => B)
  have hc : IsCompact box := isCompact_univ_pi fun _ => hB
  have inside (n : ℕ) : point n ∈ box := by
    intro left _
    exact ⟨C.layout (point n left),(hdata n left).1,C.layout.symm_apply_apply _⟩
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := hc.tendsto_subseq inside
  have conv (left : Bool) : Tendsto (fun n => point (σ n) left) atTop (𝓝 (ξ left)) :=
    (tendsto_pi_nhds.mp hconv) left
  have hδ (n : ℕ) : mixedReciprocalCut U.cut (C.layout (x n)).1 (C.layout (x n)).2.1 ∈ Icc (0 : ℝ) 1 := by
    have had := (C.admitted _).mp (Q.admitted n)
    exact ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      by linarith only [cut n]⟩
  have make (left : Bool) : ∃ F : MixedFiniteFlowOperation C, F.operation.center = ξ left := by
    let δ := fun n => mixedReciprocalCut U.cut (C.layout (x (σ n))).1 (C.layout (x (σ n))).2.1
    let z := fun n t => K.solution (x (σ n)) (mixedEndpointTime (δ n) left t)-S.stateCenter
    have hi (n : ℕ) : z n 0 = (C.layout (point (σ n) left)).2.2.2.2.1-S.stateCenter := by
      change z n 0 = (C.layout (mixedEndpointArguments C (δ n) left (x (σ n))
        (K.solution (x (σ n)) (mixedEndpointTime (δ n) left 0)))).2.2.2.2.1-S.stateCenter
      rw [mixedEndpointArguments_layout]
      rfl
    apply mixed_finite_extended_flow_operation C M N C.amplitude β C.parameterSlack β
      C.amplitude_small C.parameterSlack_small hβ hβS
      (fun n => point (σ n) left) (ξ left) (conv left)
      (fun n => (hdata (σ n) left).1) z hi
    · intro n t ht
      exact mixed_endpoint_original_derivative C (δ n) left (x (σ n))
        (Q.admitted (σ n)) (hδ (σ n)) _ t ht
    · intro n t ht
      exact (hdata (σ n) left).2 t ht
  choose F hF using make
  have hevent : ∀ᶠ n in atTop, ∀ left,
      point (σ n) left ∈ ball (F left).operation.center (F left).operation.radius := by
    apply eventually_all.mpr
    intro left
    rw [hF left]
    exact (conv left).eventually (ball_mem_nhds _ (F left).operation.radius_positive)
  obtain ⟨start,hstart⟩ := eventually_atTop.mp hevent
  refine ⟨fun n => σ (n+start),fun _ _ h => hσ (Nat.add_lt_add_right h start),F,?_,?_⟩
  · intro left
    rw [hF left]
    exact (conv left).comp (tendsto_add_atTop_nat start)
  · intro n left
    exact hstart (n+start) (by omega) left

end Hilbert16.RawPackets
