import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedFullTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # Bounded ordinary operations for the same rectified base endpoint -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension Hilbert16.TerminalModels
open scoped Topology

def layerBaseEndpointPoint (S : LayerSpec) (v : ℝ) (x : Space (S.ordinaryDimension + 2)) :
    (LayerBaseParameters S × ℝ) × ℝ :=
  (((fun j => x j.succ.succ, x (0 : Fin (S.ordinaryDimension + 1)).succ), v + x 0), 1)

theorem layerBaseEndpointPoint_analytic (S : LayerSpec) (v : ℝ)
    (x : Space (S.ordinaryDimension + 2)) : AnalyticAt ℝ (layerBaseEndpointPoint S v) x := by
  have hp (j : Fin (S.ordinaryDimension + 2)) :
      AnalyticAt ℝ (fun x : Space (S.ordinaryDimension + 2) => x j) x :=
    (ContinuousLinearMap.proj j : Space (S.ordinaryDimension + 2) →L[ℝ] ℝ).analyticAt x
  exact (((AnalyticAt.pi fun j : Fin S.ordinaryDimension => hp j.succ.succ).prod (hp _)).prod
    (analyticAt_const.add (hp 0))).prod analyticAt_const

variable {S : LayerSpec} {η : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)

/-- The closed source-state bound is strictly inside the original
rectification room. Thus its limiting endpoint has an ordinary analytic
operation on the same base chart. Source: 07-regular.tex:68–81;
10-terminal.tex:973–1029; 11-counting.tex:724–778. -/
theorem layer_rectified_base_endpoint_operation (v : ℝ)
    {U : Set (LayerBaseParameters S × ℝ)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ}
    (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
    (hreal : ∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
      layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
      V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ))
    (z : ℝ) (hz : |z| ≤ R.spec.base.stateBound) :
    ∃ B : BoundedAnalyticOperation (S.ordinaryDimension + 2),
      B.center = Fin.cons z (layerRectifiedParameter η 0) ∧
      ∀ x, B.value x = Φ (layerBaseEndpointPoint S v x) + S.base.stateCenter := by
  have hzr : |z| < R.radius := by
    change |z| ≤ R.radius / 4 + 2 * (R.radius / 4) at hz
    linarith [R.radius_positive]
  have hm := R.room (1 : ℂ) (z : ℂ) (complexify (layerRectifiedCenter S η))
    ⟨1, by norm_num, by simpa using R.radius_positive⟩
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hzr)
    (by simpa using R.radius_positive)
  have hf : realIntoComplex (Fin.cons 1 (Fin.cons z (Fin.cons 0 η))) ∈ W := by
    have hd := (R.source_domain hm).1
    have hp : complexSlowArgument (complexify (layerRectifiedCenter S η)) (1 : ℂ) (z : ℂ) =
        layerRectifiedPack S (1 : ℂ) (z : ℂ) 0 0 (layerRectifiedParameter (complexify η) 0) := by
      rw [layerRectifiedPack_slow, layerRectifiedCenter_real]
    rw [hp, layerRectifiedFlowPoint_pack] at hd
    have heq : realIntoComplex (Fin.cons 1 (Fin.cons z (Fin.cons 0 η))) =
        Fin.cons (1 : ℂ) (Fin.cons (z : ℂ) (layerRectifiedParameter (complexify η) 0)) := by
      ext j
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => Fin.cases ?_ (fun j => rfl) j) j) j
      exact Complex.ofReal_zero
    rwa [heq]
  let c : Space (S.ordinaryDimension + 2) := Fin.cons z (layerRectifiedParameter η 0)
  let O := layerBaseEndpointPoint S v ⁻¹' (U ×ˢ Ioo (-ε) (1 + ε))
  have hO : IsOpen O := (hU.prod isOpen_Ioo).preimage
    (continuous_iff_continuousAt.mpr fun x => (layerBaseEndpointPoint_analytic S v x).continuousAt)
  have hc : c ∈ O := (hreal _ hf).1
  let f := fun x : Space (S.ordinaryDimension + 2) =>
    Φ (layerBaseEndpointPoint S v x) + S.base.stateCenter
  have ha : AnalyticOnNhd ℝ f O := fun x hx =>
    ((hΦ _ hx).comp (layerBaseEndpointPoint_analytic S v x)).add analyticAt_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO c hc
  let B : BoundedAnalyticOperation (S.ordinaryDimension + 2) := {
    center := c
    radius := r / 4
    radius_positive := div_pos hr (by norm_num)
    value := f
    analytic := ha.mono fun x hx =>
      hball (Metric.ball_subset_ball (by linarith) hx) }
  exact ⟨B, rfl, fun _ => rfl⟩

end Hilbert16.RawPackets
