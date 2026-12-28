import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Exact field values and real-domain admission for the rectified kernel -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension

variable {S : LayerSpec} {η₀ : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}

/-- Every admitted source trajectory stays in the actual independent
rectification domain, including the original field's domain.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem LayerRectifiedSource.trajectory_domain {R : LayerRectifiedFieldRoom S η₀ W V}
    (Q : LayerRectifiedSource R) (x : LayerPoint R.spec) (hx : x ∈ Q.room.kernel.domain)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    complexify (LayerRectified.toSlow S (layerArgs R.spec x s (Q.room.kernel.solution x s))) ∈
      layerRectifiedDomain S W V := by
  have hm := layerArgs_mem R.spec Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack
    Q.room.pSlack_small (x, s, Q.room.kernel.solution x s) (Q.room.kernel.solution_room x hx s hs)
  apply R.source_domain
  let w : LayerRectified.LayerArgs S ℝ := layerArgs R.spec x s (Q.room.kernel.solution x s)
  change LayerRectified.toSlow S (complexify w) ∈ R.field.domain at hm
  rw [LayerRectified.toSlow_real S w] at hm
  exact hm

/-- The exact real field formula preserves all independent amplitudes,
time, state and ordinary arguments. The denominator is the actual
holomorphic input derivative, with its real value retained.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–889. -/
theorem LayerRectifiedFieldRoom.real_field (R : LayerRectifiedFieldRoom S η₀ W V)
    (t y δ z d : ℝ) (E : Space S.left.count) (H : Space S.right.count)
    (η : Space S.ordinaryDimension)
    (hvalue : V (realIntoComplex (Fin.cons t (Fin.cons y (Fin.cons δ η)))) = (z : ℂ))
    (hpartial : fderiv ℂ V (realIntoComplex (Fin.cons t (Fin.cons y (Fin.cons δ η))))
      (realIntoComplex (layerBaseFlowStateDirection S)) = (d : ℂ)) :
    R.spec.field.realValue (LayerRectified.layerPack S t E H y (layerRectifiedParameter η δ)) =
      d⁻¹ * S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => layerMiddleTime δ t) E) H)
        (fun _ : Fin 1 => z + S.base.stateCenter)) η) := by
  let w := LayerRectified.layerPack S t E H y (layerRectifiedParameter η δ)
  have hslow : LayerRectified.toSlow S (complexify w) =
      complexify (layerRectifiedPack S t y E H (layerRectifiedParameter η δ)) := by
    rw [LayerRectified.toSlow_real, LayerRectified.toSlow_layerPack]
    rfl
  have hflow : layerRectifiedFlowPoint S (complexify
      (layerRectifiedPack S t y E H (layerRectifiedParameter η δ))) =
      realIntoComplex (Fin.cons t (Fin.cons y (Fin.cons δ η))) := by
    rw [layerRectifiedFlowPoint_real, layerRectifiedFlowPoint_pack]
    rfl
  have harg : layerRectifiedArgument S V (complexify
      (layerRectifiedPack S t y E H (layerRectifiedParameter η δ))) =
      complexify (Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => layerMiddleTime δ t) E) H)
        (fun _ : Fin 1 => z + S.base.stateCenter)) η) := by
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
  change (R.field.value (LayerRectified.toSlow S (complexify w))).re = _
  rw [hslow, R.value, layerRectifiedValue, harg]
  have hD : layerRectifiedPartial S V (complexify
      (layerRectifiedPack S t y E H (layerRectifiedParameter η δ))) = (d : ℂ) := by
    unfold layerRectifiedPartial
    rw [hflow]
    exact hpartial
  rw [hD]
  have hi : (d : ℂ)⁻¹ = (d⁻¹ : ℝ) := by simp
  rw [hi]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

end Hilbert16.RawPackets
