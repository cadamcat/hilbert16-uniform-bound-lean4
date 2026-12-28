import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerDomain
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.ZeroBase
/-! # Source-output limits inside the original base endpoint chart -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension
open scoped Topology

variable {S : LayerSpec} {η : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)
  (Q : LayerRectifiedSource R)

/-- The actual same-source transfer has a finite subsequential limit in
its closed working-state bound. Eventual admission suffices, so no source
or cut is replaced. Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_rectified_source_output_limit (y : ℕ → LayerPoint R.spec)
    (hadmitted : ∀ᶠ n in atTop, y n ∈ Q.room.kernel.domain) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ z : ℝ,
      |z| ≤ R.spec.base.stateBound ∧
      Tendsto (fun n => Q.room.kernel.transfer (y (σ n))) atTop (𝓝 z) := by
  have hb : ∀ᶠ n in atTop,
      Q.room.kernel.transfer (y n) ∈ closedBall (0 : ℝ) R.spec.base.stateBound := by
    filter_upwards [hadmitted] with n hn
    have ht := (Q.room.certificate Q.positive).trajectory_room (y n) hn 1 (by norm_num)
    have hz : |Q.room.kernel.transfer (y n)| < R.spec.base.stateBound := by
      simpa only [LayerRoom.kernel, LayerRoom.certificate, LayerRectifiedFieldRoom.spec,
        zeroBase, sub_zero] using ht
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz.le
  obtain ⟨z, hz, σ, hσ, hlim⟩ :=
    (isCompact_closedBall (0 : ℝ) R.spec.base.stateBound).tendsto_subseq' hb.frequently
  exact ⟨σ, hσ, z, by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hz,
    hlim⟩

/-- A further selection packages the actual source-output endpoint as a
bounded ordinary operation. Its arguments converge to its center, while
the field room, source library, and base-flow chart remain fixed.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029;
11-counting.tex:724–778. -/
theorem layer_rectified_source_endpoint_operation (v : ℝ)
    {U : Set (LayerBaseParameters S × ℝ)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ}
    (hΦ : AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)))
    (hreal : ∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
      layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
      V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ))
    (y : ℕ → LayerPoint R.spec) (α : ℕ → Space (S.ordinaryDimension + 1))
    (hadmitted : ∀ᶠ n in atTop, y n ∈ Q.room.kernel.domain)
    (hα : Tendsto α atTop (𝓝 (layerRectifiedParameter η 0))) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ B : BoundedAnalyticOperation (S.ordinaryDimension + 2),
        (∃ z : ℝ, |z| ≤ R.spec.base.stateBound ∧
          B.center = Fin.cons z (layerRectifiedParameter η 0)) ∧
        (∀ x, B.value x = Φ (layerBaseEndpointPoint S v x) + S.base.stateCenter) ∧
        Tendsto (fun n => Fin.cons (Q.room.kernel.transfer (y (σ n))) (α (σ n)))
          atTop (𝓝 B.center) := by
  obtain ⟨σ, hσ, z, hz, hlim⟩ := layer_rectified_source_output_limit R Q y hadmitted
  obtain ⟨B, hcenter, hvalue⟩ :=
    layer_rectified_base_endpoint_operation R v hU hε hΦ hreal z hz
  refine ⟨σ, hσ, B, ⟨z, hz, hcenter⟩, hvalue, ?_⟩
  rw [hcenter]
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hlim
  · exact (tendsto_pi_nhds.mp (hα.comp hσ.tendsto_atTop)) j

end Hilbert16.RawPackets
