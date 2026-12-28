import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Independent ordinary rooms for a normalized additive segment

Strict endpoint and input limits give one ordinary ball. The clock is
restricted by one affine inequality, independently of all graph ties.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

abbrev segmentCount (S : AdditiveBSpec) :=
  1 + (S.left.count + (S.right.count + (1 + parameterCount S)))

variable {S : AdditiveBSpec} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}
  {R : SegmentFieldRoom S reference χ η δ M}

/-- The call retains the same kernel, certificate and canonical library. -/
def SegmentKernel.call (Q : SegmentKernel R) : PrimitiveCall (segmentCount S) where
  argumentCount := segmentCount S
  primitive := Q.primitive
  slot := Function.Embedding.refl _

/-- Admission on the whole independent ordinary ball and clock chamber.
The radius depends on this fixed kernel and its limiting ordinary tuple. -/
theorem SegmentKernel.independent_room (Q : SegmentKernel R)
    (z : ℕ → Space (segmentCount S))
    (E : Space S.left.count) (H : Space S.right.count) (v : ℝ)
    (hclock : Tendsto (fun n => (layerEquiv _ _ _ (z n)).1) atTop atTop)
    (hleft : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.1) atTop (𝓝 E))
    (hright : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.2.1) atTop (𝓝 H))
    (hinput : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.2.2.1) atTop (𝓝 v))
    (hparameter : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.2.2.2) atTop
      (𝓝 (normalCenter S χ η δ M)))
    (hE : ‖E‖ < Q.room.amp) (hH : ‖H‖ < Q.room.amp) (hv : |v| < Q.room.inRad) :
    Nonempty (LargeTerminalCallRoom Q.call z) := by
  let L := layerEquiv S.left.count S.right.count (parameterCount S)
  let p := normalCenter S χ η δ M
  let c := L.symm (0, E, H, v, p)
  let U : Set (Space (segmentCount S)) :=
    {x | ‖(L x).2.1‖ < Q.room.amp ∧ ‖(L x).2.2.1‖ < Q.room.amp ∧
      |(L x).2.2.2.1| < Q.room.inRad ∧ ‖(L x).2.2.2.2 - p‖ < Q.room.pSlack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.fst.norm continuous_const).inter
      ((isOpen_lt L.continuous.snd.snd.fst.norm continuous_const).inter
        ((isOpen_lt L.continuous.snd.snd.snd.fst.abs continuous_const).inter
          (isOpen_lt (L.continuous.snd.snd.snd.snd.sub continuous_const).norm continuous_const)))
  have hc : c ∈ U := by
    change ‖(L (L.symm _)).2.1‖ < _ ∧ _
    rw [L.apply_symm_apply]
    exact ⟨hE, hH, hv, by simpa only [sub_self, norm_zero] using Q.room.pSlack_pos⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c hc
  have hlim : Tendsto (fun n => Q.primitive.model.withoutClocks (z n)) atTop (𝓝 c) := by
    exact (L.symm.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds
        (hleft.prodMk_nhds (hright.prodMk_nhds (hinput.prodMk_nhds hparameter))))
  refine ⟨{ ordinaryLimit := c
            radius := r
            radius_positive := hr
            ordinary_converges := hlim
            constraintCount := 1
            coefficient := fun _ => ![1, 0]
            lower := fun _ => Q.room.thr
            admitted := ?_
            margin := ?_
            regime := hclock }⟩
  · intro x hx hq
    change ‖Q.primitive.model.withoutClocks x - c‖ < r at hx
    have hballx : Q.primitive.model.withoutClocks x ∈ Metric.ball c r := by
      exact Metric.mem_ball.mpr (by rwa [dist_eq_norm])
    have hU := hball hballx
    have ht := hq (0 : Fin 1)
    have hthr : Q.room.thr < (L x).1 := by
      change Q.room.thr < ∑ j : Fin 2, ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j x at ht
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero] at ht
      exact ht
    have hlayout : L (Q.primitive.model.withoutClocks x) =
        (0, (L x).2.1, (L x).2.2.1, (L x).2.2.2.1, (L x).2.2.2.2) :=
      L.apply_symm_apply _
    change ‖(L (Q.primitive.model.withoutClocks x)).2.1‖ < _ ∧ _ at hU
    rw [hlayout] at hU
    apply (Q.room.certificate Q.threshold_positive |>.admitted x).mpr
    change Q.room.thr < (L x).1 ∧ ‖(L x).2.1‖ < Q.room.amp ∧
      ‖(L x).2.2.1‖ < Q.room.amp ∧ |(L x).2.2.2.1 - 0| < Q.room.inRad ∧
      ‖(L x).2.2.2.2 - p‖ < Q.room.pSlack
    simpa only [sub_zero] using And.intro hthr hU
  · intro i
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hclock.eventually (eventually_ge_atTop (Q.room.thr + 1))] with n hn
    change Q.room.thr + 1 ≤ ∑ j : Fin 2,
      ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j (Q.call.arguments (z n))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero]
    exact hn

end Hilbert16.RawPackets.AdditiveBActionNormalization
