import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # The independent clock chamber of the actual integer mixed source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {S : MixedSpec} {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
  {R : MixedBoundedWFieldRoom S v ξ} {N : MixedChargeNormalization S}

def MixedIntegerSource.call (Q : MixedIntegerSource R N) : PrimitiveCall
    (1 + ((R.integerSpec N).left.count + ((R.integerSpec N).right.count + (1 + (R.integerSpec N).ordinaryDimension)))) where
  argumentCount := 1 + ((R.integerSpec N).left.count + ((R.integerSpec N).right.count + (1 + (R.integerSpec N).ordinaryDimension)))
  primitive := Q.primitive
  slot := Function.Embedding.refl _

/-- The selected source retains a full ordinary ball and a strict
independent clock half-space. The time shift and amplitudes remain
independent of the clock throughout this admitted chamber.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_integer_independent_room (Q : MixedIntegerSource R N)
    (z : ℕ → Hilbert16.TerminalAnnuli.LayerPoint (R.integerSpec N))
    (e : Space (R.integerSpec N).left.count) (h : Space (R.integerSpec N).right.count) (v : ℝ)
    (hclock : Tendsto (fun n => ((Q.room.certificate Q.positive).layout (z n)).1) atTop atTop)
    (he : Tendsto (fun n => ((Q.room.certificate Q.positive).layout (z n)).2.1) atTop (𝓝 e))
    (hh : Tendsto (fun n => ((Q.room.certificate Q.positive).layout (z n)).2.2.1) atTop (𝓝 h))
    (hv : Tendsto (fun n => ((Q.room.certificate Q.positive).layout (z n)).2.2.2.1) atTop (𝓝 v))
    (hparam : Tendsto (fun n => ((Q.room.certificate Q.positive).layout (z n)).2.2.2.2) atTop
      (𝓝 (R.integerSpec N).base.parameterCenter))
    (helt : ‖e‖ < Q.room.amp) (hhlt : ‖h‖ < Q.room.amp)
    (hvlt : |v - (R.integerSpec N).base.stateCenter| < Q.room.inRad) :
    Nonempty (LargeTerminalCallRoom Q.call z) := by
  let L := Hilbert16.TerminalAnnuli.layerEquiv (R.integerSpec N).left.count (R.integerSpec N).right.count (R.integerSpec N).ordinaryDimension
  let c := L.symm (0, e, h, v, (R.integerSpec N).base.parameterCenter)
  let U : Set (Hilbert16.TerminalAnnuli.LayerPoint (R.integerSpec N)) :=
    {x | ‖(L x).2.1‖ < Q.room.amp ∧ ‖(L x).2.2.1‖ < Q.room.amp ∧
      |(L x).2.2.2.1 - (R.integerSpec N).base.stateCenter| < Q.room.inRad ∧
      ‖(L x).2.2.2.2 - (R.integerSpec N).base.parameterCenter‖ < Q.room.pSlack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.fst.norm continuous_const).inter
      ((isOpen_lt L.continuous.snd.snd.fst.norm continuous_const).inter
        ((isOpen_lt (L.continuous.snd.snd.snd.fst.sub continuous_const).abs continuous_const).inter
          (isOpen_lt (L.continuous.snd.snd.snd.snd.sub continuous_const).norm continuous_const)))
  have hc : c ∈ U := by
    change ‖(L (L.symm _)).2.1‖ < _ ∧ ‖(L (L.symm _)).2.2.1‖ < _ ∧
      |(L (L.symm _)).2.2.2.1 - _| < _ ∧ ‖(L (L.symm _)).2.2.2.2 - _‖ < _
    rw [L.apply_symm_apply]
    simpa only [sub_self, norm_zero] using And.intro helt (And.intro hhlt (And.intro hvlt Q.room.pSlack_pos))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c hc
  have hlim : Tendsto (fun n => Q.primitive.model.withoutClocks (z n)) atTop (𝓝 c) := by
    exact (L.symm.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (he.prodMk_nhds (hh.prodMk_nhds (hv.prodMk_nhds hparam))))
  refine ⟨{ ordinaryLimit := c
            radius := r
            radius_positive := hr
            ordinary_converges := hlim
            constraintCount := 1
            coefficient := fun _ => ![1, 0]
            lower := fun _ => Q.room.thr
            admitted := ?_
            margin := ?_
            regime := ?_ }⟩
  · intro x hx hq
    have hballx : Q.primitive.model.withoutClocks x ∈ Metric.ball c r := by
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact hx
    have hU := hball hballx
    have ht := hq (0 : Fin 1)
    have hsum : (∑ j : Fin 2, ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j x) = (L x).1 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero]
      rfl
    have hthr : Q.room.thr < (L x).1 := by
      change Q.room.thr < ∑ j : Fin 2, ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j x at ht
      rwa [hsum] at ht
    have hlayout : L (Q.primitive.model.withoutClocks x) =
        (0, (L x).2.1, (L x).2.2.1, (L x).2.2.2.1, (L x).2.2.2.2) := L.apply_symm_apply _
    change ‖(L (Q.primitive.model.withoutClocks x)).2.1‖ < _ ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.1‖ < _ ∧
      |(L (Q.primitive.model.withoutClocks x)).2.2.2.1 - _| < _ ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.2 - _‖ < _ at hU
    rw [hlayout] at hU
    exact ((Q.room.certificate Q.positive).admitted x).mpr ⟨hthr, hU⟩
  · intro i
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hclock.eventually (eventually_ge_atTop (Q.room.thr + 1))] with n hn
    change Q.room.thr + 1 ≤ ∑ j : Fin 2,
      ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j (Q.call.arguments (z n))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero]
    exact hn
  · exact hclock

end Hilbert16.RawPackets
