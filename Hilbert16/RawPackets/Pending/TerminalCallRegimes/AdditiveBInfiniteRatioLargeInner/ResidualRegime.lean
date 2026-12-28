import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Independent rooms of residual additive source calls

A strict ordinary limit lies in one open nonclock ball. Two affine clock
inequalities supply admission on its whole independent chamber, with
positive margins on the retained infinite-ratio sequence.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

/-- The native call retains the source kernel, certificate and library. -/
def LargeInnerResidualSourceKernel.call {S : AdditiveBSpec} (Q : LargeInnerResidualSourceKernel S) :
    PrimitiveCall (bDim S) where
  argumentCount := bDim S
  primitive := Q.primitive
  slot := Function.Embedding.refl _

/-- Strict limits of the independent ordinary coordinates construct a
whole ordinary ball and a two-inequality affine clock chamber. -/
theorem LargeInnerResidualSourceKernel.independent_room {S : AdditiveBSpec}
    (Q : LargeInnerResidualSourceKernel S) (z : ℕ → Space (bDim S))
    (δ : ℝ) (χ : Space S.slow.count)
    (hclock : Tendsto (fun n => (Q.certificate.layout (z n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (Q.certificate.layout (z n)).2.1 /
      (Q.certificate.layout (z n)).1) atTop atTop)
    (hδ : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.1) atTop (𝓝 δ))
    (hχ : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.1) atTop (𝓝 χ))
    (he : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.1) atTop (𝓝 0))
    (hd : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.2.1) atTop (𝓝 0))
    (hv : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.2.2.1)
      atTop (𝓝 S.stateCenter))
    (hη : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.2.2.2)
      atTop (𝓝 S.parameterCenter))
    (hδsmall : |δ| < Q.room.amp) (hχsmall : ‖χ‖ < Q.room.amp) :
    Nonempty (LargeTerminalCallRoom Q.call z) := by
  let L := Q.certificate.layout
  let p := L.symm (0, 0, δ, χ, 0, 0, S.stateCenter, S.parameterCenter)
  let U : Set (Space (bDim S)) := {x |
    |(L x).2.2.1| < Q.room.amp ∧ ‖(L x).2.2.2.1‖ < Q.room.amp ∧
    ‖(L x).2.2.2.2.1‖ < Q.room.amp ∧ ‖(L x).2.2.2.2.2.1‖ < Q.room.amp ∧
    |(L x).2.2.2.2.2.2.1 - S.stateCenter| < Q.room.inRad ∧
    ‖(L x).2.2.2.2.2.2.2 - S.parameterCenter‖ < Q.room.pSlack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.snd.fst.abs continuous_const).inter
      ((isOpen_lt L.continuous.snd.snd.snd.fst.norm continuous_const).inter
        ((isOpen_lt L.continuous.snd.snd.snd.snd.fst.norm continuous_const).inter
          ((isOpen_lt L.continuous.snd.snd.snd.snd.snd.fst.norm continuous_const).inter
            ((isOpen_lt (L.continuous.snd.snd.snd.snd.snd.snd.fst.sub
              continuous_const).abs continuous_const).inter
              (isOpen_lt (L.continuous.snd.snd.snd.snd.snd.snd.snd.sub
                continuous_const).norm continuous_const)))))
  have hp : p ∈ U := by
    change |(L (L.symm _)).2.2.1| < _ ∧ _
    rw [L.apply_symm_apply]
    exact ⟨hδsmall, hχsmall, by simpa only [norm_zero] using Q.room.amp_pos,
      by simpa only [norm_zero] using Q.room.amp_pos,
      by simpa only [sub_self, abs_zero] using Q.room.inRad_pos,
      by simpa only [sub_self, norm_zero] using Q.room.pSlack_pos⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  have hlim : Tendsto (fun n => Q.primitive.model.withoutClocks (z n)) atTop (𝓝 p) := by
    exact (L.symm.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (hδ.prodMk_nhds (hχ.prodMk_nhds
          (he.prodMk_nhds (hd.prodMk_nhds (hv.prodMk_nhds hη)))))))
  refine ⟨{ ordinaryLimit := p
            radius := r
            radius_positive := hr
            ordinary_converges := hlim
            constraintCount := 2
            coefficient := ![![1, 0], ![-4, 1]]
            lower := ![Q.room.thr, 0]
            admitted := ?_
            margin := ?_
            regime := ?_ }⟩
  · intro x hx hq
    change ‖Q.primitive.model.withoutClocks x - p‖ < r at hx
    have hU := hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm] :
      dist (Q.primitive.model.withoutClocks x) p < r))
    have hlayout : L (Q.primitive.model.withoutClocks x) =
        (0, 0, (L x).2.2.1, (L x).2.2.2.1, (L x).2.2.2.2.1,
          (L x).2.2.2.2.2.1, (L x).2.2.2.2.2.2.1, (L x).2.2.2.2.2.2.2) :=
      L.apply_symm_apply _
    change |(L (Q.primitive.model.withoutClocks x)).2.2.1| < _ ∧ _ at hU
    rw [hlayout] at hU
    have hfirst := hq (0 : Fin 2)
    have hsecond := hq (1 : Fin 2)
    change Q.room.thr < ∑ j : Fin 2, ![(1 : ℝ), 0] j *
      Q.call.primitive.model.clock j x at hfirst
    change (0 : ℝ) < ∑ j : Fin 2, ![(-4 : ℝ), 1] j *
      Q.call.primitive.model.clock j x at hsecond
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero] at hfirst hsecond
    change Q.room.thr < (L x).1 at hfirst
    change (0 : ℝ) < -4 * (L x).1 + (L x).2.1 at hsecond
    have hguard : 4 * (L x).1 < (L x).2.1 := by linarith only [hsecond]
    apply (Q.certificate.admitted x).mpr
    rw [Q.threshold_eq, Q.amplitude_eq, Q.input_eq, Q.parameter_eq]
    exact ⟨hfirst, hguard, hU⟩
  · intro i
    fin_cases i
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hclock.eventually_ge_atTop (Q.room.thr + 1)] with n hn
      change Q.room.thr + 1 ≤ ∑ j : Fin 2, ![(1 : ℝ), 0] j *
        Q.call.primitive.model.clock j (Q.call.arguments (z n))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero]
      exact hn
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hclock.eventually_ge_atTop 1, hratio.eventually_ge_atTop 5] with n hn hnr
      have hpos : 0 < (L (z n)).1 := zero_lt_one.trans_le hn
      have hh := (le_div_iff₀ hpos).mp hnr
      change (0 : ℝ) + 1 ≤ ∑ j : Fin 2, ![(-4 : ℝ), 1] j *
        Q.call.primitive.model.clock j (Q.call.arguments (z n))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      change 0 + 1 ≤ -4 * (L (z n)).1 + (L (z n)).2.1
      linarith only [hh, hn]
  · exact ⟨hratio, Or.inl hclock⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
