import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
/-! # One fixed cut admits the actual original inputs to the rectified source -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerRectifiedParameter_tendsto {p : ℕ} {η : ℕ → Space p} {δ : ℕ → ℝ}
    {η₀ : Space p} {δ₀ : ℝ} (hη : Tendsto η atTop (𝓝 η₀)) (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n => layerRectifiedParameter (η n) (δ n)) atTop
      (𝓝 (layerRectifiedParameter η₀ δ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact hδ
  · exact (tendsto_pi_nhds.mp hη) j

def layerRectifiedArguments {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) {η : Space S.ordinaryDimension}
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}
    (R : LayerRectifiedFieldRoom S η W V) (v A : ℝ) (x : Space a) : LayerPoint R.spec :=
  (layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)).symm
    ((C.layout x).1 - 2 * A, layerProfiles S.left A 1 (C.layout x).2.1,
      layerProfiles S.right A 1 (C.layout x).2.2.1,
      K.solution x (A / (C.layout x).1) - S.base.stateCenter - v,
      layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1))

end Hilbert16.RawPackets
