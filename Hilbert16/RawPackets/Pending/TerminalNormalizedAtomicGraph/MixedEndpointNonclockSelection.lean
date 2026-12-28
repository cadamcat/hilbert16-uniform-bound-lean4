import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointWorkingCompactness
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # A common compact selection of both endpoint nonclock tuples -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- One compact choice retains both endpoint profiles and actual initial
states, with a strict working-state margin. Neither endpoint needs to be
admitted to the original smaller input box, and their clocks may diverge.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem mixed_endpoint_nonclock_selection
    (U : MixedUndampedPreparedSource C V limit r rates)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence))
    (cut : ∀ n, mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
      (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (β : ℝ) (ξ : Bool → Space a),
      0 < β ∧ β < S.stateRadius ∧
      (∀ left, C.layout (ξ left) ∈ mixedFiniteParameterBox S 0 0 C.amplitude β C.parameterSlack) ∧
      (∀ left, Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks
        (mixedUndampedEndpointArguments C U.cut left (sequence (V.subsequence (Q.subsequence (σ n))))))
          atTop (𝓝 (ξ left))) ∧
      ∀ n left t, t ∈ Icc (0 : ℝ) 1 →
        |K.solution (sequence (V.subsequence (Q.subsequence (σ n))))
          (mixedEndpointTime (mixedReciprocalCut U.cut
            (C.layout (sequence (V.subsequence (Q.subsequence (σ n))))).1
            (C.layout (sequence (V.subsequence (Q.subsequence (σ n))))).2.1) left t)-S.stateCenter| ≤ β := by
  obtain ⟨β,hβ,hβS,hbox⟩ := mixed_endpoint_working_compactness C working
  let x := fun n => sequence (V.subsequence (Q.subsequence n))
  let δ := fun n => mixedReciprocalCut U.cut (C.layout (x n)).1 (C.layout (x n)).2.1
  have hδ (n : ℕ) : δ n ∈ Icc (0 : ℝ) 1 := by
    have had := (C.admitted _).mp (Q.admitted n)
    exact ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      by linarith only [cut n]⟩
  let B := C.layout.symm '' mixedFiniteParameterBox S 0 0 C.amplitude β C.parameterSlack
  have hB : IsCompact B :=
    (mixedFiniteParameterBox_compact S 0 0 C.amplitude β C.parameterSlack).image C.layout.symm.continuous
  let point := fun n left => (PrimitiveCertificate.mixed S C).withoutClocks
    (mixedUndampedEndpointArguments C U.cut left (x n))
  have inside (n : ℕ) : point n ∈ Set.pi univ (fun _ : Bool => B) := by
    intro left _
    exact ⟨C.layout (point n left),(hbox (x n) (Q.admitted n) (δ n) (hδ n) left).1,
      C.layout.symm_apply_apply _⟩
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := (isCompact_univ_pi fun _ : Bool => hB).tendsto_subseq inside
  refine ⟨σ,hσ,β,ξ,hβ,hβS,?_,fun left => tendsto_pi_nhds.mp hconv left,?_⟩
  · intro left
    obtain ⟨p,hp,heq⟩ := hξ left (mem_univ _)
    rw [← heq,C.layout.apply_symm_apply]
    exact hp
  · intro n left t ht
    exact (hbox (x (σ n)) (Q.admitted (σ n)) (δ (σ n)) (hδ (σ n)) left).2 t ht

end Hilbert16.RawPackets
