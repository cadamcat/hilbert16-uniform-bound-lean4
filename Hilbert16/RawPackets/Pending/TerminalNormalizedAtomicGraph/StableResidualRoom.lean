import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableFlow
/-! # Independent clock chambers of source-backed stable calls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.BoxKernels
open scoped Topology

def StableResidualSource.primitive {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b) :
    AdmittedPrimitive ((S.ordinaryDimension + 1) + 1 + 1) where
  kernel := Q.room.kernel
  model := .stable b.spec Q.room.certificate
  library := Q.library
  state_room := Q.room.stateRoom
  working_room := ⟨b.spec.stateRadius / 4, div_pos b.spec.stateRadius_positive (by norm_num),
    by linarith only [b.spec.stateRadius_positive], fun x hx t ht =>
      ((stableSolution_spec b.spec x (Q.room.domain_sub hx)).2 t ht).2.2⟩

def StableResidualSource.call {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b) :
    PrimitiveCall ((S.ordinaryDimension + 1) + 1 + 1) where
  argumentCount := (S.ordinaryDimension + 1) + 1 + 1
  primitive := Q.primitive
  slot := Function.Embedding.refl _

/-- The same source-backed kernel has an ordinary ball and one strict
independent clock inequality. Neither admission nor its working room uses
the residual clock/shift graph relation.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem stable_residual_independent_room {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (z : ℕ → Space ((S.ordinaryDimension + 1) + 1 + 1)) (v : ℝ)
    (hclock : Tendsto (fun n => (Q.room.certificate.layout (z n)).1) atTop atTop)
    (hinput : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.1) atTop (𝓝 v))
    (hparameter : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2) atTop
      (𝓝 (stableResidualParameter η 0))) (hv : |v| < Q.room.amp) :
    Nonempty (LargeTerminalCallRoom Q.call z) := by
  let L := stableLayout (S.ordinaryDimension + 1)
  let c := L.symm (0, v, stableResidualParameter η 0)
  let U : Set (Space ((S.ordinaryDimension + 1) + 1 + 1)) :=
    {x | |(L x).2.1| < Q.room.amp ∧
      ‖(L x).2.2 - stableResidualParameter η 0‖ < Q.room.slack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.fst.abs continuous_const).inter
      (isOpen_lt (L.continuous.snd.snd.sub continuous_const).norm continuous_const)
  have hc : c ∈ U := by
    change |(L (L.symm _)).2.1| < _ ∧ ‖(L (L.symm _)).2.2 - _‖ < _
    rw [L.apply_symm_apply]
    simpa only [sub_self, norm_zero] using And.intro hv Q.room.slack_pos
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c hc
  have hlim : Tendsto (fun n => Q.primitive.model.withoutClocks (z n)) atTop (𝓝 c) := by
    exact (L.symm.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (hinput.prodMk_nhds hparameter))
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
    have hsum : (∑ j : Fin 2, ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j x) =
        (L x).1 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero]
      rfl
    have hthr : Q.room.thr < (L x).1 := by
      change Q.room.thr < ∑ j : Fin 2, ![(1 : ℝ), 0] j * Q.call.primitive.model.clock j x at ht
      rw [hsum] at ht
      exact ht
    have hlayout : L (Q.primitive.model.withoutClocks x) = (0, (L x).2.1, (L x).2.2) :=
      L.apply_symm_apply _
    change |(L (Q.primitive.model.withoutClocks x)).2.1| < Q.room.amp ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2 - stableResidualParameter η 0‖ < Q.room.slack at hU
    rw [hlayout] at hU
    apply (Q.room.certificate.admitted x).mpr
    exact ⟨hthr, hU.1, hU.2⟩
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
