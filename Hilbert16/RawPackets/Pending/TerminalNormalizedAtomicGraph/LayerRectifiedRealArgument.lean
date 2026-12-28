import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
/-! # The exact old real field argument under base-flow reconstruction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.ComplexExtension

theorem layerRectifiedArgument_real_pack (S : LayerSpec)
    (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (t y δ z : ℝ)
    (E : Space S.left.count) (H : Space S.right.count) (η : Space S.ordinaryDimension)
    (hvalue : V (realIntoComplex (Fin.cons t (Fin.cons y (Fin.cons δ η)))) = (z : ℂ)) :
    layerRectifiedArgument S V (complexify
      (layerRectifiedPack S t y E H (layerRectifiedParameter η δ))) =
      complexify (Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => layerMiddleTime δ t) E) H)
        (fun _ : Fin 1 => z + S.base.stateCenter)) η) := by
  have hflow : layerRectifiedFlowPoint S (complexify
      (layerRectifiedPack S t y E H (layerRectifiedParameter η δ))) =
      realIntoComplex (Fin.cons t (Fin.cons y (Fin.cons δ η))) := by
    rw [layerRectifiedFlowPoint_real, layerRectifiedFlowPoint_pack]
    rfl
  unfold layerRectifiedArgument
  rw [hflow, hvalue]
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [layerRectifiedOldTime, layerRectifiedOrdinary, layerRectifiedTime,
            layerRectifiedPack, layerRectifiedParameter, layerMiddleTime, complexify]
        · simp [layerRectifiedLeft, layerRectifiedPack, complexify]
      · simp [layerRectifiedRight, layerRectifiedPack, complexify]
    · simp [complexify]
  · simp [layerRectifiedOrdinary, layerRectifiedPack, layerRectifiedParameter, complexify]

end Hilbert16.RawPackets
