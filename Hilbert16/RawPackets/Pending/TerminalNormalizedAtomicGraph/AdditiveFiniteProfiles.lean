import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteEndpoint
import Hilbert16.TerminalModels.BoundedActionProfiles
/-! # Analytic original additive profiles at positive physical clocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalModels

/-- Every independent physical profile is analytic while its physical
point and clock denominators are positive. Source: 10-terminal.tex:846–945. -/
theorem additive_physical_profiles_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : AdditiveBSpec) (q Q δ w : E → ℝ) (χ : E → Space S.slow.count)
    (e : E → Space S.left.count) (d : E → Space S.right.count)
    (v : E → ℝ) (η : E → Space S.ordinaryDimension) (x : E)
    (hq : AnalyticAt ℝ q x) (hQ : AnalyticAt ℝ Q x) (hδ : AnalyticAt ℝ δ x)
    (hw : AnalyticAt ℝ w x) (hχ : AnalyticAt ℝ χ x) (he : AnalyticAt ℝ e x)
    (hd : AnalyticAt ℝ d x) (hv : AnalyticAt ℝ v x) (hη : AnalyticAt ℝ η x)
    (hqpos : 0 < q x) (hQpos : 0 < Q x) (hwpos : 0 < w x) :
    AnalyticAt ℝ (fun y => Fin.append (Fin.append (Fin.append (Fin.append
      (slowProfiles S.slow (q y) (Q y) (w y) (χ y))
      (additiveLeftProfiles S.left S.leftPower (q y) (δ y) (w y) (e y)))
      (additiveRightProfiles S.right S.rightPower (q y) (Q y) (δ y) (w y) (d y)))
      (fun _ : Fin 1 => v y)) (η y)) x := by
  have hrq := hw.div hq hqpos.ne'
  have hrQ := hw.div hQ hQpos.ne'
  have hA : AnalyticAt ℝ (fun y => action (q y) (δ y) (w y)) x :=
    hw.add ((hδ.mul hq).mul ((analyticAt_log (div_pos hwpos hqpos)).comp (f := fun y => w y / q y) hrq))
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [Fin.append_left, slowProfiles]
          have hc := ((ContinuousLinearMap.proj j : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
          split_ifs
          · exact hc.mul (analyticAt_positive_rpow _ x _ hrq (div_pos hwpos hqpos))
          · exact hc.mul (analyticAt_positive_rpow _ x _ hrQ (div_pos hwpos hQpos))
        · simp only [Fin.append_right, Fin.append_left, additiveLeftProfiles]
          exact (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he |>.mul
            (analyticAt_positive_rpow _ x _ hrq (div_pos hwpos hqpos))).mul
            ((analyticAt_const.mul (hA.sub hq)).rexp')
      · simp only [Fin.append_right, Fin.append_left, additiveRightProfiles]
        exact (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd |>.mul
          (analyticAt_positive_rpow _ x _ hrQ (div_pos hwpos hQpos))).mul
          ((analyticAt_const.mul (hQ.sub hA)).rexp')
    · simpa only [Fin.append_right, Fin.append_left] using hv
  · simpa only [Fin.append_right, Function.comp_def, ContinuousLinearMap.proj_apply] using
      ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη

end Hilbert16.RawPackets
