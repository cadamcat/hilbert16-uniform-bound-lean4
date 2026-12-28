import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelInteriorSolution
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Analytic shifted-source arguments on the old independent cut domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}

namespace MixedBoundaryClockData

theorem parameters_analytic (D : MixedBoundaryClockData C sequence) (x : Space a) :
    AnalyticAt ℝ D.parameters x := by
  have h := (mixedBoundedWParameters_analytic D.referenceCertificate (D.referencePoint x)).comp
    (D.referencePoint_analytic x)
  simpa only [Function.comp_def,D.reference_parameters] using h

end MixedBoundaryClockData
namespace MixedBoundaryFiniteSource

variable (F : MixedBoundaryFiniteSource D limit)

theorem stateArguments_formula (A : ℝ) (x : Space a) (z : ℝ) :
    F.stateArguments A x z = (layerEquiv F.normalization.left.count F.normalization.right.count
      (mixedIntegerOrdinaryCount D.spec)).symm
      (F.clock x-2*A,
        layerProfiles F.normalization.left A 1 (mixedPositiveAmplitudes D.spec.left (C.layout x).2.2.1),
        layerProfiles F.normalization.right A 1 (mixedPositiveAmplitudes D.spec.right (C.layout x).2.2.2.1),z-F.interior.center,
        mixedIntegerParameter (F.shift A x) (D.parameters x)) := by
  unfold stateArguments mixedIntegerStateArguments
  rw [D.reference_layout,D.reference_parameters]
  rfl

/-- A supplied incoming state and every bounded coefficient copy vary
independently on the old nonzero-clock domain.
Source: 10-terminal.tex:846–945; 11-counting.tex:724–778. -/
theorem stateArguments_analytic (A : ℝ) (x : Space a) (hL : (C.layout x).1 ≠ 0)
    {f : Space a → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => F.stateArguments A y (f y)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq : AnalyticAt ℝ F.clock x := (analyticAt_fst.comp hl).div_const (c := (F.normalization.scale : ℝ))
  have hqne : F.clock x ≠ 0 := div_ne_zero hL (Nat.cast_ne_zero.mpr F.normalization.scale_positive.ne')
  have hδ : AnalyticAt ℝ (F.shift A) x := analyticAt_const.div hq hqne
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hE : AnalyticAt ℝ (fun y => layerProfiles F.normalization.left A 1
      (mixedPositiveAmplitudes D.spec.left (C.layout y).2.2.1)) x := by
    apply AnalyticAt.pi
    intro j
    by_cases hp : 0 < D.spec.left.intercept j
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_true] using!
        (((ContinuousLinearMap.proj j : Space D.spec.left.count →L[ℝ] ℝ).analyticAt _).comp he).mul analyticAt_const
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_false,zero_mul] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (0 : ℝ)) x)
  have hH : AnalyticAt ℝ (fun y => layerProfiles F.normalization.right A 1
      (mixedPositiveAmplitudes D.spec.right (C.layout y).2.2.2.1)) x := by
    apply AnalyticAt.pi
    intro j
    by_cases hp : 0 < D.spec.right.intercept j
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_true] using!
        (((ContinuousLinearMap.proj j : Space D.spec.right.count →L[ℝ] ℝ).analyticAt _).comp hd).mul analyticAt_const
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_false,zero_mul] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (0 : ℝ)) x)
  have hα : AnalyticAt ℝ (fun y => mixedIntegerParameter (F.shift A y) (D.parameters y)) x := by
    apply AnalyticAt.pi
    intro j
    refine Fin.cases hδ (fun j => ?_) j
    exact ((ContinuousLinearMap.proj j : Space (mixedBoundedWParameterCount D.spec) →L[ℝ] ℝ).analyticAt _).comp
      (D.parameters_analytic x)
  simp_rw [F.stateArguments_formula]
  exact ((layerEquiv F.normalization.left.count F.normalization.right.count
    (mixedIntegerOrdinaryCount D.spec)).symm.toContinuousLinearMap.analyticAt _).comp
      ((hq.sub analyticAt_const).prod (hE.prod (hH.prod ((hf.sub analyticAt_const).prod hα))))

def cutDomain (A : ℝ) : Set (Space a) := {x | x ∈ K.domain ∧ 2*A < F.clock x}

theorem cutDomain_open (A : ℝ) : IsOpen (F.cutDomain A) :=
  K.domain_open.inter (isOpen_lt continuous_const (C.layout.continuous.fst.div_const _))

/-- The actual old cut state has analytic dependence on all independent
old arguments, strictly inside the original time interval.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem arguments_analytic (A : ℝ) (hA : 0 < A) :
    AnalyticOnNhd ℝ (F.arguments A) (F.cutDomain A) := by
  intro x hx
  have hL : 0 < (C.layout x).1 := ((C.admitted _).mp hx.1).1
  have hq := F.normalization.clock_positive hL
  have ht : AnalyticAt ℝ (F.shift A) x := analyticAt_const.div
    ((analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt x)).div_const (c := (F.normalization.scale : ℝ))) hq.ne'
  have htime : F.shift A x ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hA hq,(div_lt_one hq).mpr ((by linarith : A < 2*A).trans hx.2)⟩
  have hz : AnalyticAt ℝ (fun y => K.solution y (F.shift A y)) x :=
    (kernel_interior_solution_analytic K _ ⟨hx.1,htime⟩).comp (analyticAt_id.prod ht)
  have h := F.stateArguments_analytic A x hL.ne' hz
  simpa only [F.stateArguments_actual] using h

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
