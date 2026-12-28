import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelInteriorSolution
/-! # Analytic old states at independently moving interior physical points -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAPhysicalTime_interior {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : w ∈ Ioo (C.layout x).1 (C.outerEndpoint x)) :
    additiveAPhysicalTime C x w ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < C.outerEndpoint x - (C.layout x).1 := sub_pos.mpr (C.endpoint x hx).1
  unfold additiveAPhysicalTime
  split_ifs
  · exact ⟨div_pos (sub_pos.mpr hw.1) hd,
      (div_lt_one hd).mpr (sub_lt_sub_right hw.2 _)⟩
  · exact ⟨div_pos (sub_pos.mpr hw.2) hd,
      (div_lt_one hd).mpr (sub_lt_sub_left hw.1 _)⟩

theorem additiveAPhysicalTime_analytic {x : Space a} (hx : x ∈ K.domain)
    {w : Space a → ℝ} (hw : AnalyticAt ℝ w x) :
    AnalyticAt ℝ (fun y => additiveAPhysicalTime C y (w y)) x := by
  have hq := analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt x)
  have hp := C.endpoint_analytic x hx
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  unfold additiveAPhysicalTime
  split_ifs
  · exact (hw.sub hq).div (hp.sub hq) hd
  · exact (hp.sub hw).div (hp.sub hq) hd

/-- Evaluation of the actual old trajectory at an analytic interior
physical point is analytic in every old independent argument. The chosen
solution is identified through analytic ODE dependence and uniqueness.
Source: 10-terminal.tex:890–945. -/
theorem additiveAPhysicalState_analytic {x : Space a} (hx : x ∈ K.domain)
    {w : Space a → ℝ} (hw : AnalyticAt ℝ w x)
    (hpoint : w x ∈ Ioo (C.layout x).1 (C.outerEndpoint x)) :
    AnalyticAt ℝ (fun y => additiveAPhysicalState C y (w y)) x := by
  exact (kernel_interior_solution_analytic K _ ⟨hx, additiveAPhysicalTime_interior C hx hpoint⟩).comp
    (analyticAt_id.prod (additiveAPhysicalTime_analytic C hx hw))

end Hilbert16.RawPackets
