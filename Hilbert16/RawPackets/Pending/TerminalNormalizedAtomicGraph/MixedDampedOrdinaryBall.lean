import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Full independent ordinary balls for damped mixed sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- Strict ordinary margins extend to a full ball, uniformly over the
two independent positive clocks. No clock-ratio tie is substituted in
this admission statement. Source: 10-terminal.tex:973–1029. -/
theorem mixed_damped_independent_ordinary_ball {S : MixedSpec} (Q : MixedDampedMiddleSource S)
    (ξ : MixedPoint S)
    (he : ‖((mixedEquiv _ _ _) ξ).2.2.1‖ < Q.room.amp)
    (hd : ‖((mixedEquiv _ _ _) ξ).2.2.2.1‖ < Q.room.amp)
    (hv : |((mixedEquiv _ _ _) ξ).2.2.2.2.1-S.stateCenter| < Q.room.inRad)
    (hη : ‖((mixedEquiv _ _ _) ξ).2.2.2.2.2-S.parameterCenter‖ < Q.room.pSlack) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : MixedPoint S,
      ‖Q.primitive.model.withoutClocks y-ξ‖ < r →
      0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
      y ∈ Q.room.kernel.domain := by
  let L := mixedEquiv S.left.count S.right.count S.ordinaryDimension
  let U : Set (MixedPoint S) := {y | ‖(L y).2.2.1‖ < Q.room.amp ∧
    ‖(L y).2.2.2.1‖ < Q.room.amp ∧ |(L y).2.2.2.2.1-S.stateCenter| < Q.room.inRad ∧
      ‖(L y).2.2.2.2.2-S.parameterCenter‖ < Q.room.pSlack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.snd.fst.norm continuous_const).inter
      ((isOpen_lt L.continuous.snd.snd.snd.fst.norm continuous_const).inter
        ((isOpen_lt (L.continuous.snd.snd.snd.snd.fst.sub continuous_const).abs continuous_const).inter
          (isOpen_lt (L.continuous.snd.snd.snd.snd.snd.sub continuous_const).norm continuous_const)))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen ξ ⟨he,hd,hv,hη⟩
  refine ⟨r,hr,?_⟩
  intro y hy hL hW
  have hU := hball (show Q.primitive.model.withoutClocks y ∈ ball ξ r from by
    simpa only [mem_ball,dist_eq_norm] using hy)
  have hlayout : L (Q.primitive.model.withoutClocks y) = (0,0,(L y).2.2) := L.apply_symm_apply _
  change ‖(L (Q.primitive.model.withoutClocks y)).2.2.1‖ < _ ∧
    ‖(L (Q.primitive.model.withoutClocks y)).2.2.2.1‖ < _ ∧
    |(L (Q.primitive.model.withoutClocks y)).2.2.2.2.1-S.stateCenter| < _ ∧
    ‖(L (Q.primitive.model.withoutClocks y)).2.2.2.2.2-S.parameterCenter‖ < _ at hU
  rw [hlayout] at hU
  have hnew := Q.admitted_arguments (L y).1 (L y).2.1 (L y).2.2.1 (L y).2.2.2.1
    (L y).2.2.2.2.1 (L y).2.2.2.2.2 hL hW hU.1 hU.2.1 hU.2.2.1 hU.2.2.2
  change L.symm (L y) ∈ Q.room.kernel.domain at hnew
  simpa only [L.symm_apply_apply] using hnew

end Hilbert16.RawPackets
