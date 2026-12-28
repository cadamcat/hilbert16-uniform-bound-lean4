import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointAnalyticArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Open sequential admission for the mixed transfer composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
  (R : MixedBoundedWFieldRoom S v ξ) (Q : MixedIntegerSource R N)

def mixedEndpointEntryDomain (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) : Set (Space a) :=
  mixedIntegerCutDomain C N A ∩ (mixedLeftOperationArguments C N A) ⁻¹' ball L.center L.radius

def mixedIntegerCompositeSourceDomain (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) : Set (Space a) :=
  mixedEndpointEntryDomain C N A L ∩ (mixedIntegerCompositeArguments C N R A L) ⁻¹' Q.room.kernel.domain

def mixedIntegerCompositeDomain (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) : Set (Space a) :=
  mixedIntegerCompositeSourceDomain C N R Q A (op true) ∩
    (mixedRightOperationArguments C N R Q A (op true)) ⁻¹' ball (op false).center (op false).radius

theorem mixedEndpointEntryDomain_open (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    IsOpen (mixedEndpointEntryDomain C N A L) :=
  (show AnalyticOnNhd ℝ (mixedLeftOperationArguments C N A) (mixedIntegerCutDomain C N A) from
    fun x hx => mixedLeftOperationArguments_analytic C N A x hx.1).continuousOn.isOpen_inter_preimage
      (mixedIntegerCutDomain_open C N A) isOpen_ball

theorem mixedIntegerCompositeSourceDomain_open (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    IsOpen (mixedIntegerCompositeSourceDomain C N R Q A L) :=
  (show AnalyticOnNhd ℝ (mixedIntegerCompositeArguments C N R A L) (mixedEndpointEntryDomain C N A L) from
    fun x hx => mixedIntegerCompositeArguments_analytic C N R A L x hx.1.1 hx.2).continuousOn.isOpen_inter_preimage
      (mixedEndpointEntryDomain_open C N A L) Q.room.kernel.domain_open

/-- The SAME source output and its inverse bounded damping gauge are
analytic on the sequential domain where that source is actually admitted.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedIntegerCompositeMiddle_analytic (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    AnalyticOnNhd ℝ (mixedIntegerCompositeMiddle C N R Q A L)
      (mixedIntegerCompositeSourceDomain C N R Q A L) := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq : AnalyticAt ℝ (fun x => N.clock (C.layout x).1) x :=
    (analyticAt_fst.comp hl).div_const (c := (N.scale : ℝ))
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hqpos := N.clock_positive ((C.admitted x).mp hx.1.1.1).1
  have ht : AnalyticAt ℝ (fun x => 1-A/N.clock (C.layout x).1) x :=
    analyticAt_const.sub (analyticAt_const.div hq hqpos.ne')
  have hv : AnalyticAt ℝ (fun x => Q.room.kernel.transfer (mixedIntegerCompositeArguments C N R A L x)) x :=
    (Q.room.kernel.transfer_analytic _ hx.2).comp
      (mixedIntegerCompositeArguments_analytic C N R A L x hx.1.1.1 hx.1.2)
  have hg : AnalyticAt ℝ (fun x => if S.damped then
      Real.exp (-(C.layout x).2.1*(1-A/N.clock (C.layout x).1)) else 1) x := by
    cases h : S.damped
    · simpa only [h,Bool.false_eq_true,ite_false] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (1 : ℝ)) x)
    · simpa only [h,ite_true] using! (hW.neg.mul ht).rexp'
  exact hg.mul (analyticAt_const.add hv)

theorem mixedRightOperationArguments_analytic (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    AnalyticOnNhd ℝ (mixedRightOperationArguments C N R Q A L)
      (mixedIntegerCompositeSourceDomain C N R Q A L) := by
  intro x hx
  exact mixed_strip_state_arguments_analytic C N A false x hx.1.1.1
    (mixedIntegerCompositeMiddle_analytic C N R Q A L x hx)

theorem mixedIntegerCompositeDomain_open (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    IsOpen (mixedIntegerCompositeDomain C N R Q A op) :=
  (mixedRightOperationArguments_analytic C N R Q A (op true)).continuousOn.isOpen_inter_preimage
    (mixedIntegerCompositeSourceDomain_open C N R Q A (op true)) isOpen_ball

/-- Each stage of the explicit full transfer is analytic on the same
open domain defined by its strict successive admissions.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixed_integer_composition_analytic (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    AnalyticOnNhd ℝ (mixedLeftOperationArguments C N A) (mixedIntegerCompositeDomain C N R Q A op) ∧
    AnalyticOnNhd ℝ (mixedIntegerCompositeArguments C N R A (op true)) (mixedIntegerCompositeDomain C N R Q A op) ∧
    AnalyticOnNhd ℝ (mixedIntegerCompositeMiddle C N R Q A (op true)) (mixedIntegerCompositeDomain C N R Q A op) ∧
    AnalyticOnNhd ℝ (mixedRightOperationArguments C N R Q A (op true)) (mixedIntegerCompositeDomain C N R Q A op) ∧
    AnalyticOnNhd ℝ (mixedIntegerCompositeTransfer C N R Q A op) (mixedIntegerCompositeDomain C N R Q A op) := by
  refine ⟨fun x hx => mixedLeftOperationArguments_analytic C N A x hx.1.1.1.1,
    fun x hx => mixedIntegerCompositeArguments_analytic C N R A (op true) x hx.1.1.1.1 hx.1.1.2,
    (mixedIntegerCompositeMiddle_analytic C N R Q A (op true)).mono inter_subset_left,
    (mixedRightOperationArguments_analytic C N R Q A (op true)).mono inter_subset_left,?_⟩
  intro x hx
  exact ((op false).analytic _ (ball_subset_ball (by linarith [(op false).radius_positive]) hx.2)).comp
    (mixedRightOperationArguments_analytic C N R Q A (op true) x hx.1)

end Hilbert16.RawPackets
