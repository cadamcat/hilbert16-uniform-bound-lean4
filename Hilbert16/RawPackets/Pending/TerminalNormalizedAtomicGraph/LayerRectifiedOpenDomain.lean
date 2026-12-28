import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelInteriorSolution
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # A common open old domain for the actual rectified reconstruction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)
  {η₀ : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η₀ W V)

def layerCutDomain (A : ℝ) : Set (Space a) := {x | x ∈ K.domain ∧ 2 * A < (C.layout x).1}

theorem layerCutDomain_open (A : ℝ) : IsOpen (layerCutDomain C A) :=
  K.domain_open.inter (isOpen_lt continuous_const (continuous_fst.comp C.layout.continuous))

/-- The original middle input, its cut time and both reanchored amplitudes
are analytic functions of all the old independent arguments on the cut
domain. This analyticity precedes every use of finite old derivatives.
Source: 10-terminal.tex:846–945. -/
theorem layer_rectified_arguments_analytic (v A : ℝ) (hA : 0 < A) :
    AnalyticOnNhd ℝ (layerRectifiedArguments C R v A) (layerCutDomain C A) := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have he := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hqpos := C.threshold_positive.trans ((C.admitted x).mp hx.1).1
  have ht : AnalyticAt ℝ (fun x => A / (C.layout x).1) x := analyticAt_const.div hq hqpos.ne'
  have htime : A / (C.layout x).1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hA hqpos, (div_lt_one hqpos).mpr ((by linarith : A < 2 * A).trans hx.2)⟩
  have hz : AnalyticAt ℝ (fun x => K.solution x (A / (C.layout x).1)) x :=
    (kernel_interior_solution_analytic K _ ⟨hx.1, htime⟩).comp (analyticAt_id.prod ht)
  have hE : AnalyticAt ℝ (fun x => layerProfiles S.left A 1 (C.layout x).2.1) x := by
    apply AnalyticAt.pi
    intro j
    exact layerProfiles_coord_analytic S.left j analyticAt_const analyticAt_const
      (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he)
  have hH : AnalyticAt ℝ (fun x => layerProfiles S.right A 1 (C.layout x).2.2.1) x := by
    apply AnalyticAt.pi
    intro j
    exact layerProfiles_coord_analytic S.right j analyticAt_const analyticAt_const
      (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd)
  have hα : AnalyticAt ℝ
      (fun x => layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1)) x := by
    apply AnalyticAt.pi
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ht
    · exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη
  exact ((layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)).symm.toContinuousLinearMap.analyticAt _).comp
    ((hq.sub analyticAt_const).prod (hE.prod (hH.prod (((hz.sub analyticAt_const).sub analyticAt_const).prod hα))))

def layerRectifiedCommonDomain (Q : LayerRectifiedSource R) (v A : ℝ) : Set (Space a) :=
  layerCutDomain C A ∩ (layerRectifiedArguments C R v A) ⁻¹' Q.room.kernel.domain

/-- The original and rectified flow identities hold on an actual open
set of old independent arguments, with the same selected source kernel.
Source: 10-terminal.tex:846–945. -/
theorem layerRectifiedCommonDomain_open (Q : LayerRectifiedSource R) (v A : ℝ) (hA : 0 < A) :
    IsOpen (layerRectifiedCommonDomain C R Q v A) :=
  (layer_rectified_arguments_analytic C R v A hA).continuousOn.isOpen_inter_preimage
    (layerCutDomain_open C A) Q.room.kernel.domain_open

end Hilbert16.RawPackets
