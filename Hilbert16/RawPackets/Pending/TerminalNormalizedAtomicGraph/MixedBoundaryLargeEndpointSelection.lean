import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # A common compact choice of both normalized endpoint coefficient tuples -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- The closed bounds are the original coefficient bounds, with a broad
working-state disk. No numerical reference admission is required.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem endpoint_box (left : Bool) {x : Space a} (hx : x ∈ K.domain)
    (hδ : F.shift x ∈ Icc (0 : ℝ) 1) (v β : ℝ) (hv : |v-D.spec.stateCenter| ≤ β) :
    D.referenceCertificate.layout (F.endpointArguments left x v) ∈
      mixedFiniteParameterBox D.spec ((D.arguments x).1*F.shift x)
        ((D.arguments x).2.1*F.shift x) C.amplitude β C.parameterSlack := by
  rw [F.endpoint_layout]
  have hb := D.reference_box hx
  let p : MixedFiniteParameters D.spec := ((D.arguments x).1,(D.arguments x).2.1,
    (D.arguments x).2.2.1,(D.arguments x).2.2.2.1,v,(D.arguments x).2.2.2.2.2)
  have hp : p ∈ mixedFiniteParameterBox D.spec (D.arguments x).1 (D.arguments x).2.1
      C.amplitude β C.parameterSlack := by
    refine ⟨⟨hb.1.1,hb.1.2.1,hb.1.2.2.1,hb.1.2.2.2.1,?_,hb.1.2.2.2.2.2⟩,hb.2.1,hb.2.2⟩
    simpa only [mem_closedBall,Real.dist_eq] using! hv
  exact mixedFiniteEndpointParameters_box hp (F.shift x) hδ left v _ _ hv le_rfl le_rfl

/-- One finite product compactness selection retains both endpoints and
the same middle source, graph and independent chamber. The whole endpoint
paths stay inside the original working disk. Source: 10-terminal.tex:973–1029. -/
theorem endpoint_nonclock_selection (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (Q : MixedBoundaryLargeAuxiliary F)
    (cut : ∀ n, F.shift (sequence (F.index (Q.subsequence n))) < 1/2) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ (β : ℝ) (ξ : Bool → MixedPoint D.spec),
      0 < β ∧ β < D.spec.stateRadius ∧
      (∀ left, D.referenceCertificate.layout (ξ left) ∈
        mixedFiniteParameterBox D.spec 0 0 C.amplitude β C.parameterSlack) ∧
      (∀ left, Tendsto (fun n => (PrimitiveCertificate.mixed D.spec D.referenceCertificate).withoutClocks
        (F.actualEndpointArguments left (sequence (F.index (Q.subsequence (σ n)))))) atTop (𝓝 (ξ left))) ∧
      ∀ n left t, t ∈ Icc (0 : ℝ) 1 →
        |K.solution (sequence (F.index (Q.subsequence (σ n))))
          (mixedEndpointTime (F.shift (sequence (F.index (Q.subsequence (σ n))))) left t)-D.spec.stateCenter| ≤ β := by
  obtain ⟨β,hβ,hβS,hwork⟩ := D.working_paths working
  let R := D.referenceCertificate
  let x := fun n => sequence (F.index (Q.subsequence n))
  have hδ (n : ℕ) : F.shift (x n) ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds F.cut _ _ F.cut_positive.le
      (D.arguments_positive (Q.admitted n)).1 (D.arguments_positive (Q.admitted n)).2).1,
      (cut n).le.trans (by norm_num)⟩
  let B := R.layout.symm '' mixedFiniteParameterBox D.spec 0 0 C.amplitude β C.parameterSlack
  have hB : IsCompact B :=
    (mixedFiniteParameterBox_compact D.spec 0 0 C.amplitude β C.parameterSlack).image R.layout.symm.continuous
  let point := fun n left => (PrimitiveCertificate.mixed D.spec R).withoutClocks (F.actualEndpointArguments left (x n))
  have hs (n : ℕ) (left : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hwork (x n) (Q.admitted n) _ (mixedEndpointTime_mem _ left (hδ n) t ht)).1
  have inside (n : ℕ) : point n ∈ Set.pi univ (fun _ : Bool => B) := by
    intro left _
    have hb := F.endpoint_box left (Q.admitted n) (hδ n) _ β (hs n left 0 (by norm_num))
    refine ⟨R.layout (point n left),?_,R.layout.symm_apply_apply _⟩
    simp only [point,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,hb.1.2.2⟩,?_,?_⟩ <;>
      intro j <;> simp only [mul_zero,add_zero] <;> exact le_rfl
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := (isCompact_univ_pi fun _ : Bool => hB).tendsto_subseq inside
  refine ⟨σ,hσ,β,ξ,hβ,hβS,?_,fun left => tendsto_pi_nhds.mp hconv left,?_⟩
  · intro left
    obtain ⟨p,hp,heq⟩ := hξ left (mem_univ _)
    rw [← heq,R.layout.apply_symm_apply]; exact hp
  · intro n left t ht; exact hs (σ n) left t ht

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
