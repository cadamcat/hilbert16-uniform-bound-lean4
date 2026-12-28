import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointExtendedBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # Positive actual slopes give compact endpoint tuples in working boxes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

abbrev mixedUndampedEndpointArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ) (left : Bool) (x : Space a) : Space a :=
  mixedDampedEndpointArguments C A left x

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- Both elapsed endpoint clocks have finite limits at a positive actual
slope. The coefficient copies in the endpoint field remain independent.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_undamped_positive_endpoint_clock_limits
    (U : MixedUndampedPreparedSource C V limit r rates) (hr : 0 < r) :
    Tendsto (fun n => mixedReciprocalEndpointLength U.cut
      (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1)
      atTop (𝓝 (U.cut*(1+r⁻¹))) ∧
    Tendsto (fun n => mixedReciprocalEndpointDamping U.cut
      (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1)
      atTop (𝓝 (U.cut*(1+r))) := by
  constructor
  · simpa only [mixedReciprocalEndpointLength,inv_div] using
      (tendsto_const_nhds (x := U.cut)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (U.ratio_limit.inv₀ hr.ne'))
  · exact (tendsto_const_nhds (x := U.cut)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add U.ratio_limit)

/-- Actual endpoint tuples and their whole trajectories stay in one
compact finite-clock box with the original working-state radius. This
does not demand admission of the new endpoint input to the old kernel.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–789. -/
theorem mixed_undamped_positive_endpoint_box
    (U : MixedUndampedPreparedSource C V limit r rates) (hr : 0 < r)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence))
    (cut : ∀ n, mixedReciprocalCut U.cut (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
      (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1 < 1/2) :
    ∃ M N β : ℝ, 0 ≤ β ∧ β < S.stateRadius ∧ ∀ n (left : Bool),
      C.layout (mixedUndampedEndpointArguments C U.cut left
        (sequence (V.subsequence (Q.subsequence n)))) ∈
          mixedFiniteParameterBox S M N C.amplitude β C.parameterSlack ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |K.solution (sequence (V.subsequence (Q.subsequence n)))
          (mixedEndpointTime (mixedReciprocalCut U.cut
            (C.layout (sequence (V.subsequence (Q.subsequence n)))).1
            (C.layout (sequence (V.subsequence (Q.subsequence n)))).2.1) left t)-S.stateCenter| ≤ β := by
  obtain ⟨ρ,β,hρ,hρS,hβ,hβS,hwork⟩ := working
  obtain ⟨hl,hw⟩ := mixed_undamped_positive_endpoint_clock_limits U hr
  obtain ⟨M,hM⟩ := hl.bddAbove_range
  obtain ⟨N,hN⟩ := hw.bddAbove_range
  refine ⟨M,N,β,hβ.le,hβS,?_⟩
  intro n left
  let x := sequence (V.subsequence (Q.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp (Q.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      by linarith only [cut n]⟩
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |K.solution x (mixedEndpointTime δ left t)-S.stateCenter| ≤ β :=
    (hwork x (Q.admitted n) _ (mixedEndpointTime_mem δ left hδ t ht)).2.2
  refine ⟨?_,hs⟩
  apply mixed_endpoint_extended_box_mem C δ left x (Q.admitted n) hδ _ β M N
    (hs 0 (by norm_num))
  · calc
      (C.layout x).1*δ = mixedReciprocalEndpointLength U.cut (C.layout x).1 (C.layout x).2.1 :=
        (mixedReciprocalCut_clock_identities U.cut (C.layout x).1 (C.layout x).2.1 had.1.ne' had.2.1.ne').1
      _ ≤ M := hM (mem_range_self (Q.subsequence n))
  · calc
      (C.layout x).2.1*δ = mixedReciprocalEndpointDamping U.cut (C.layout x).1 (C.layout x).2.1 :=
        (mixedReciprocalCut_clock_identities U.cut (C.layout x).1 (C.layout x).2.1 had.1.ne' had.2.1.ne').2
      _ ≤ N := hN (mem_range_self (Q.subsequence n))

end Hilbert16.RawPackets
