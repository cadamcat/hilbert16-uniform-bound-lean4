import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Independent affine chambers for source-backed additive middle calls -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def AdditiveAMiddleSource.call {S : AdditiveASpec} (Q : AdditiveAMiddleSource S) :
    PrimitiveCall (Hilbert16.BoxKernels.addDim S.slow.count S.ordinaryDimension) where
  argumentCount := Hilbert16.BoxKernels.addDim S.slow.count S.ordinaryDimension
  primitive := Q.primitive
  slot := Function.Embedding.refl _

/-- A strict ordinary limit leaves one full independent ball. The two
affine inequalities retain both the large-inner-clock threshold and the
outer-to-inner guard, with positive margins on the actual sequence.
Source: 10-terminal.tex:316–330,973–1029; 11-counting.tex:724–778,838–871. -/
theorem additiveA_middle_independent_room {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (z : ℕ → Space (Hilbert16.BoxKernels.addDim S.slow.count S.ordinaryDimension))
    (δ : ℝ) (χ : Space S.slow.count) (v threshold : ℝ)
    (hthreshold : 1 < threshold) (hthr : Q.room.thr < threshold)
    (inner : ∀ n, threshold < (Q.room.certificate.layout (z n)).1)
    (ratio : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.1 /
      (Q.room.certificate.layout (z n)).1) atTop atTop)
    (selected : Tendsto (fun n => (Q.room.certificate.layout (z n)).1) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (Q.room.certificate.layout (z n)).1) atTop (𝓝 q))
    (hδ : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2.1) atTop (𝓝 δ))
    (hχ : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2.2.1) atTop (𝓝 χ))
    (hv : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2.2.2.1) atTop (𝓝 v))
    (hη : Tendsto (fun n => (Q.room.certificate.layout (z n)).2.2.2.2.2) atTop (𝓝 S.parameterCenter))
    (hδlt : |δ| < Q.room.amp) (hχlt : ‖χ‖ < Q.room.amp) (hvlt : |v| < Q.room.amp) :
    Nonempty (LargeTerminalCallRoom Q.call z) := by
  let L := Q.room.certificate.layout
  let c := L.symm (0, 0, δ, χ, v, S.parameterCenter)
  let U := {x | |(L x).2.2.1| < Q.room.amp ∧ ‖(L x).2.2.2.1‖ < Q.room.amp ∧
    |(L x).2.2.2.2.1| < Q.room.amp ∧ ‖(L x).2.2.2.2.2 - S.parameterCenter‖ < Q.room.pSlack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.snd.fst.abs continuous_const).inter
      ((isOpen_lt L.continuous.snd.snd.snd.fst.norm continuous_const).inter
        ((isOpen_lt L.continuous.snd.snd.snd.snd.fst.abs continuous_const).inter
          (isOpen_lt (L.continuous.snd.snd.snd.snd.snd.sub continuous_const).norm continuous_const)))
  have hc : c ∈ U := by
    change |(L (L.symm _)).2.2.1| < _ ∧ ‖(L (L.symm _)).2.2.2.1‖ < _ ∧
      |(L (L.symm _)).2.2.2.2.1| < _ ∧ ‖(L (L.symm _)).2.2.2.2.2 - _‖ < _
    rw [L.apply_symm_apply]
    simpa only [sub_self, norm_zero] using ⟨hδlt, hχlt, hvlt, Q.room.pSlack_pos⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c hc
  have hlim : Tendsto (fun n => Q.primitive.model.withoutClocks (z n)) atTop (𝓝 c) :=
    (L.symm.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (hδ.prodMk_nhds (hχ.prodMk_nhds (hv.prodMk_nhds hη)))))
  have hgap := (additive_infinite_ratio_affine_gaps
    (fun n => (L (z n)).1) (fun n => (L (z n)).2.1) threshold hthreshold inner ratio).1 4
  refine ⟨{ ordinaryLimit := c
            radius := r
            radius_positive := hr
            ordinary_converges := hlim
            constraintCount := 2
            coefficient := ![![1, 0], ![-4, 1]]
            lower := ![Q.room.thr, 0]
            admitted := ?_
            margin := ?_
            regime := ?_ }⟩
  · intro x hx hclock
    have hxball : Q.primitive.model.withoutClocks x ∈ Metric.ball c r := by
      apply Metric.mem_ball.mpr
      rwa [dist_eq_norm]
    have hU := hball hxball
    have hlayout : L (Q.primitive.model.withoutClocks x) =
        (0, 0, (L x).2.2.1, (L x).2.2.2.1, (L x).2.2.2.2.1, (L x).2.2.2.2.2) := L.apply_symm_apply _
    change |(L (Q.primitive.model.withoutClocks x)).2.2.1| < _ ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.1‖ < _ ∧
      |(L (Q.primitive.model.withoutClocks x)).2.2.2.2.1| < _ ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.2.2 - _‖ < _ at hU
    rw [hlayout] at hU
    have h0 := hclock (0 : Fin 2)
    have h1 := hclock (1 : Fin 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add] at h0 h1
    have hq : Q.room.thr < (L x).1 := h0
    have hp : 4 * (L x).1 < (L x).2.1 := by
      change 0 < -4 * (L x).1 + (L x).2.1 at h1
      linarith only [h1]
    exact (Q.room.certificate.admitted x).mpr ⟨hq, hp, hU⟩
  · intro i
    fin_cases i
    · refine ⟨(threshold - Q.room.thr) / 2, by linarith only [hthr], ?_⟩
      filter_upwards [] with n
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ',
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero]
      change Q.room.thr + (threshold - Q.room.thr) / 2 ≤ (L (z n)).1
      linarith only [inner n, hthr]
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hgap.eventually_ge_atTop 1] with n hn
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ',
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, zero_add]
      change 1 ≤ -4 * (L (z n)).1 + (L (z n)).2.1
      linarith only [hn]
  · exact ⟨ratio, selected⟩

end Hilbert16.RawPackets
