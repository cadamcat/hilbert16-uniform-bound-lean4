import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryShiftedRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFinitePathRestriction
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Original endpoint paths in the independent shifted mixed coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}

namespace MixedBoundaryClockData

/-- The numerical reference chart is used only as coordinates. The closed
bounds here are the original admitted bounds and original rate constraints.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem reference_box (D : MixedBoundaryClockData C sequence) {x : Space a} (hx : x ∈ K.domain) :
    D.arguments x ∈ mixedFiniteParameterBox D.spec (D.arguments x).1 (D.arguments x).2.1
      C.amplitude C.inputRadius C.parameterSlack := by
  obtain ⟨hl,hw,_,_,_,_,_,he,hd,hz,hη⟩ := (C.admitted x).mp hx
  have hb := mixedFiniteParameterBox_original_mem C x hx _ _ le_rfl le_rfl
  refine ⟨⟨⟨(D.arguments_positive hx).1.le,le_rfl⟩,
    ⟨(D.arguments_positive hx).2.le,le_rfl⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa only [mem_closedBall,dist_zero_right] using! he.le
  · simpa only [mem_closedBall,dist_zero_right] using! hd.le
  · simpa only [mem_closedBall,Real.dist_eq] using! hz.le
  · simpa only [mem_closedBall,dist_eq_norm] using! hη.le
  · intro j
    change Fin S.left.count at j
    change 0 ≤ ((mixedBoundaryRates S.left D.root D.sign).intercept j : ℝ)*(C.layout x).1+
      ((mixedBoundaryRates S.left D.root D.sign).slope j : ℝ)*
        ((D.sign : ℝ)*((C.layout x).2.1-(D.root : ℝ)*(C.layout x).1))
    rw [mixedBoundaryRates_affine S.left D.root D.sign D.sign_unit]
    exact hb.2.1 j
  · intro j
    change Fin S.right.count at j
    change 0 ≤ ((mixedBoundaryRates S.right D.root D.sign).intercept j : ℝ)*(C.layout x).1+
      ((mixedBoundaryRates S.right D.root D.sign).slope j : ℝ)*
        ((D.sign : ℝ)*((C.layout x).2.1-(D.root : ℝ)*(C.layout x).1))
    rw [mixedBoundaryRates_affine S.right D.root D.sign D.sign_unit]
    exact hb.2.2 j

end MixedBoundaryClockData
namespace MixedBoundaryFiniteSource

variable (F : MixedBoundaryFiniteSource D limit)

def endpointArguments (A : ℝ) (left : Bool) (x : Space a) (v : ℝ) :=
  mixedEndpointArguments D.referenceCertificate (F.shift A x) left (D.referencePoint x) v

def actualEndpointArguments (A : ℝ) (left : Bool) (x : Space a) :=
  F.endpointArguments A left x (K.solution x (mixedEndpointTime (F.shift A x) left 0))

theorem endpoint_layout (A : ℝ) (left : Bool) (x : Space a) (v : ℝ) :
    D.referenceCertificate.layout (F.endpointArguments A left x v) =
      mixedFiniteEndpointParameters D.spec (D.arguments x) (F.shift A x) left v := by
  rw [endpointArguments,mixedEndpointArguments_layout,D.reference_layout]

/-- Both complete old endpoint paths solve the broad normalized field,
without numerical admission to the reference kernel.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem endpoint_derivative (A : ℝ) (left : Bool) {x : Space a} (hx : x ∈ K.domain)
    (hδ : F.shift A x ∈ Icc (0 : ℝ) 1) (v t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x (mixedEndpointTime (F.shift A x) left u)-D.spec.stateCenter)
      (mixedFiniteField D.spec (D.referenceCertificate.layout (F.endpointArguments A left x v),t,
        K.solution x (mixedEndpointTime (F.shift A x) left t)-D.spec.stateCenter)) t := by
  have hd := ((D.original_path hx _ (mixedEndpointTime_mem _ left hδ t ht)).1).comp t
    (mixedEndpointTime_derivative (F.shift A x) left t)
  rw [F.endpoint_layout,mixedFiniteEndpoint_field]
  simpa only [Function.comp_def,mul_comm] using! hd

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
