import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Full ordinary balls for independent undamped mixed cones -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- Strict ordinary margins give one ball admitted for every independent
clock pair in the fixed cone. No graph tie is used for admission.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_independent_ordinary_ball {S : MixedSpec} (Q : MixedUndampedMiddleSource S)
    (D : MixedUndampedSlopeCone Q) (ξ : MixedPoint S)
    (he : ‖((mixedEquiv _ _ _) ξ).2.2.1‖ < Q.room.amp)
    (hd : ‖((mixedEquiv _ _ _) ξ).2.2.2.1‖ < Q.room.amp)
    (hv : |((mixedEquiv _ _ _) ξ).2.2.2.2.1-S.stateCenter| < Q.room.inRad)
    (hη : ‖((mixedEquiv _ _ _) ξ).2.2.2.2.2-S.parameterCenter‖ < Q.room.pSlack) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : MixedPoint S,
      ‖Q.primitive.model.withoutClocks y-ξ‖ < ε →
      0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
      D.lower < ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 →
      ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 < D.upper →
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
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen ξ ⟨he,hd,hv,hη⟩
  refine ⟨ε,hε,?_⟩
  intro y hy hL hW hlo hup
  have hU := hball (show Q.primitive.model.withoutClocks y ∈ ball ξ ε from by
    simpa only [mem_ball,dist_eq_norm] using hy)
  have hlayout : L (Q.primitive.model.withoutClocks y) = (0,0,(L y).2.2) := L.apply_symm_apply _
  change ‖(L (Q.primitive.model.withoutClocks y)).2.2.1‖ < _ ∧
    ‖(L (Q.primitive.model.withoutClocks y)).2.2.2.1‖ < _ ∧
    |(L (Q.primitive.model.withoutClocks y)).2.2.2.2.1-S.stateCenter| < _ ∧
    ‖(L (Q.primitive.model.withoutClocks y)).2.2.2.2.2-S.parameterCenter‖ < _ at hU
  rw [hlayout] at hU
  obtain ⟨hm,hl,hr,hfl,hfr⟩ := D.guards _ hlo hup
  have had := Q.admitted_arguments (L y).1 (L y).2.1 (L y).2.2.1 (L y).2.2.2.1
    (L y).2.2.2.2.1 (L y).2.2.2.2.2 hL hW hm hl hr hfl hfr hU.1 hU.2.1 hU.2.2.1 hU.2.2.2
  change L.symm (L y) ∈ Q.room.kernel.domain at had
  simpa only [L.symm_apply_apply] using had

end Hilbert16.RawPackets
