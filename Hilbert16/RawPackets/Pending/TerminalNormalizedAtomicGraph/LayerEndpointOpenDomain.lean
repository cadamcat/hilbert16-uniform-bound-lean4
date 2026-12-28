import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelInteriorSolution
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The full endpoint composition holds on an open old-argument domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)

theorem layer_strip_state_arguments_analytic (A : ℝ) (left : Bool) (x : Space a)
    (hqne : (C.layout x).1 ≠ 0) {f : Space a → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun x => layerStripStateArguments C A left x (f x)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have he := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hE : AnalyticAt ℝ (fun x => layerProfiles S.left ((C.layout x).1 - A) 1 (C.layout x).2.1) x := by
    apply AnalyticAt.pi
    intro j
    exact layerProfiles_coord_analytic S.left j (hq.sub analyticAt_const) analyticAt_const
      (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he)
  have hH : AnalyticAt ℝ (fun x => layerProfiles S.right ((C.layout x).1 - A) 1 (C.layout x).2.2.1) x := by
    apply AnalyticAt.pi
    intro j
    exact layerProfiles_coord_analytic S.right j (hq.sub analyticAt_const) analyticAt_const
      (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd)
  apply ((layerEquiv S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.analyticAt _).comp
  cases left
  · exact (hq.inv hqne).prod (hE.prod (hd.prod (hf.prod hη)))
  · exact (hq.inv hqne).prod (he.prod (hH.prod (hf.prod hη)))

/-- The original strip arguments remain jointly analytic in the old
independent variables at both endpoints of a positive fixed cut.
Source: 10-terminal.tex:846–945. -/
theorem layer_strip_ordinary_arguments_analytic (A : ℝ) (hA : 0 < A) (left : Bool) :
    AnalyticOnNhd ℝ (layerStripOrdinaryArguments C A left) (layerCutDomain C A) := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hqpos := C.threshold_positive.trans ((C.admitted x).mp hx.1).1
  cases left
  · have hδ : A / (C.layout x).1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hA hqpos, (div_lt_one hqpos).mpr ((by linarith : A < 2 * A).trans hx.2)⟩
    have ht : AnalyticAt ℝ (fun x => 1 - A / (C.layout x).1) x :=
      analyticAt_const.sub (analyticAt_const.div hq hqpos.ne')
    have hz : AnalyticAt ℝ (fun x => K.solution x (1 - A / (C.layout x).1)) x :=
      (kernel_interior_solution_analytic K _ ⟨hx.1, by constructor <;> linarith [hδ.1, hδ.2]⟩).comp
        (analyticAt_id.prod ht)
    have hana := layer_strip_state_arguments_analytic C A false x hqpos.ne' hz
    convert hana using 1
    funext y
    simp only [layerStripStateArguments, layerStripOrdinaryArguments, layerStripOriginalParameters,
      layerStripTime, Bool.false_eq_true, ite_false, sub_zero, mul_one, div_eq_mul_inv]
  · have hin := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
    have hana := layer_strip_state_arguments_analytic C A true x hqpos.ne' hin
    change AnalyticAt ℝ (layerLeftOperationArguments C A) x at hana
    apply hana.congr
    filter_upwards [K.domain_open.mem_nhds hx.1] with y hy
    exact layerLeftOperationArguments_original C A y hy

variable {η : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)
  (Q : LayerRectifiedSource R)

def layerRectifiedCompositeDomain (v A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) : Set (Space a) :=
  (layerRectifiedCommonDomain C R Q v A ∩
    (layerStripOrdinaryArguments C A true) ⁻¹' Metric.ball (op true).center (op true).radius) ∩
  (layerRectifiedCommonDomain C R Q v A ∩
    (layerStripOrdinaryArguments C A false) ⁻¹' Metric.ball (op false).center (op false).radius)

theorem layerRectifiedCompositeDomain_open (v A : ℝ) (hA : 0 < A)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) :
    IsOpen (layerRectifiedCompositeDomain C R Q v A op) := by
  have hopen := layerRectifiedCommonDomain_open C R Q v A hA
  have ha (left : Bool) : AnalyticOnNhd ℝ (layerStripOrdinaryArguments C A left)
      (layerRectifiedCommonDomain C R Q v A) :=
    (layer_strip_ordinary_arguments_analytic C A hA left).mono inter_subset_left
  exact ((ha true).continuousOn.isOpen_inter_preimage hopen Metric.isOpen_ball).inter
    ((ha false).continuousOn.isOpen_inter_preimage hopen Metric.isOpen_ball)

end Hilbert16.RawPackets
