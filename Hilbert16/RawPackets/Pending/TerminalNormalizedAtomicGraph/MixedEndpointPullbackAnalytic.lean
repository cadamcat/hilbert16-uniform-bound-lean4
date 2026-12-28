import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
/-! # Analytic endpoint reanchoring under independent coordinate pullbacks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- An independent analytic coordinate map and incoming state preserve
analytic endpoint reanchoring. No reference admission is required.
Source: 10-terminal.tex:846–945,973–1029. -/
theorem mixed_endpoint_pullback_arguments_analytic
    {d a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (left : Bool) (x : Space d) {g : Space d → Space a} (hg : AnalyticAt ℝ g x)
    {δ f : Space d → ℝ} (hδ : AnalyticAt ℝ δ x) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => mixedEndpointArguments C (δ y) left (g y) (f y)) x := by
  have hl := (C.layout.toContinuousLinearMap.analyticAt (g x)).comp hg
  have hL := analyticAt_fst.comp hl
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hl
  have hp (R : MixedRateList) (e : Space d → Space R.count) (he : AnalyticAt ℝ e x)
      (t : Space d → ℝ) (ht : AnalyticAt ℝ t x) :
      AnalyticAt ℝ (fun y => mixedFiniteProfiles R (C.layout (g y)).1
        (C.layout (g y)).2.1 (t y) (e y)) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedFiniteProfiles_coord_analytic R j hL hW ht
      (((ContinuousLinearMap.proj j : Space R.count →L[ℝ] ℝ).analyticAt _).comp he)
  apply (C.layout.symm.toContinuousLinearMap.analyticAt _).comp
  cases left
  · exact (hL.mul hδ).prod ((hW.mul hδ).prod
      ((hp S.left _ he _ (analyticAt_const.sub hδ)).prod
        ((hp S.right _ hd _ analyticAt_const).prod (hf.prod hη))))
  · exact (hL.mul hδ).prod ((hW.mul hδ).prod
      ((hp S.left _ he _ analyticAt_const).prod
        ((hp S.right _ hd _ (analyticAt_const.sub hδ)).prod (hf.prod hη))))

end Hilbert16.RawPackets
