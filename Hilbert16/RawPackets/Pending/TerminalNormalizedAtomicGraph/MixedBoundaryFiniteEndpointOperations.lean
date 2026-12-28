import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Both ordinary shifted endpoint operations from one compact selection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryFiniteSource D limit}

/-- Both full independent endpoint tuples have one compact choice, on a
further subsequence of the same source's actual call. Whole old endpoint
paths and original closed coefficient bounds give the ordinary operations.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedBoundaryFiniteCall.endpoint_operations (B : MixedBoundaryFiniteCall F)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ O : Bool → MixedFiniteFlowOperation D.referenceCertificate,
        (∀ left, Tendsto (fun n => F.actualEndpointArguments B.cut left
          (sequence (F.index (B.subsequence (σ n))))) atTop (𝓝 (O left).operation.center)) ∧
        ∀ n left, F.actualEndpointArguments B.cut left (sequence (F.index (B.subsequence (σ n)))) ∈
          ball (O left).operation.center (O left).operation.radius := by
  obtain ⟨β,hβ,hβS,hdata⟩ := F.actual_endpoint_boxes working admitted large B.cut B.cut_positive.le
  obtain ⟨start,hstart⟩ := eventually_atTop.mp (B.strictMono.tendsto_atTop.eventually hdata)
  let x := fun n => sequence (F.index (B.subsequence (n+start)))
  let point := fun n left => F.actualEndpointArguments B.cut left (x n)
  have data (n : ℕ) := hstart (n+start) (by omega)
  let box := D.referenceCertificate.layout.symm ''
    mixedFiniteParameterBox D.spec (B.cut*(F.normalization.scale : ℝ)) 1 C.amplitude β C.parameterSlack
  have hc : IsCompact box :=
    (mixedFiniteParameterBox_compact D.spec _ 1 C.amplitude β C.parameterSlack).image
      D.referenceCertificate.layout.symm.continuous
  have inside (n : ℕ) : point n ∈ Set.pi univ (fun _ : Bool => box) := by
    intro left _
    exact ⟨D.referenceCertificate.layout (point n left),(data n).2 left |>.1,
      D.referenceCertificate.layout.symm_apply_apply _⟩
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := (isCompact_univ_pi fun _ : Bool => hc).tendsto_subseq inside
  have conv (left : Bool) : Tendsto (fun n => point (σ n) left) atTop (𝓝 (ξ left)) :=
    tendsto_pi_nhds.mp hconv left
  have make (left : Bool) : ∃ O : MixedFiniteFlowOperation D.referenceCertificate,
      O.operation.center = ξ left := by
    let z := fun n t => K.solution (x (σ n)) (mixedEndpointTime (F.shift B.cut (x (σ n))) left t)-D.spec.stateCenter
    have hi (n : ℕ) : z n 0 = (D.referenceCertificate.layout (point (σ n) left)).2.2.2.2.1-D.spec.stateCenter := by
      change z n 0 = (D.referenceCertificate.layout (F.actualEndpointArguments B.cut left (x (σ n)))).2.2.2.2.1-_
      rw [MixedBoundaryFiniteSource.actualEndpointArguments,F.endpoint_layout]
      rfl
    apply mixed_finite_extended_flow_operation D.referenceCertificate
      (B.cut*(F.normalization.scale : ℝ)) 1 C.amplitude β C.parameterSlack β
      C.amplitude_small C.parameterSlack_small hβ.le hβS
      (fun n => point (σ n) left) (ξ left) (conv left)
      (fun n => ((data (σ n)).2 left).1) z hi
    · intro n t ht
      exact F.endpoint_derivative B.cut left (admitted _) (data (σ n)).1 _ t ht
    · intro n t ht
      exact ((data (σ n)).2 left).2 t ht
  choose O hO using make
  have hevent : ∀ᶠ n in atTop, ∀ left,
      point (σ n) left ∈ ball (O left).operation.center (O left).operation.radius := by
    apply eventually_all.mpr
    intro left
    rw [hO left]
    exact (conv left).eventually (ball_mem_nhds _ (O left).operation.radius_positive)
  obtain ⟨tail,htail⟩ := eventually_atTop.mp hevent
  refine ⟨fun n => σ (n+tail)+start,
    fun _ _ h => Nat.add_lt_add_right (hσ (Nat.add_lt_add_right h tail)) start,O,?_,?_⟩
  · intro left
    rw [hO left]
    exact (conv left).comp (tendsto_add_atTop_nat tail)
  · intro n left
    exact htail (n+tail) (by omega) left

end Hilbert16.RawPackets
