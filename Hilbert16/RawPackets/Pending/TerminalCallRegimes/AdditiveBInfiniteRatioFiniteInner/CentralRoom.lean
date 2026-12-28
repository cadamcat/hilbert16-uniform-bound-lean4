import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Independent rooms for the central additive call

Strict limits of all nonclock arguments leave an ordinary ball. Two
affine clock inequalities describe its independent admitted chamber.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

def ResidualSourceKernel.call {S : AdditiveBSpec} (Q : ResidualSourceKernel S) :
    PrimitiveCall (bDim S) where
  argumentCount := bDim S
  primitive := Q.primitive
  slot := Function.Embedding.refl _

/-- Both the ordinary ball and the affine clock chamber apply before
any relations among the original independent arguments are imposed. -/
theorem ResidualSourceKernel.independent_room {S : AdditiveBSpec}
    (Q : ResidualSourceKernel S) (z : ℕ → Space (bDim S))
    (c : Space (bDim S)) (q₀ : ℝ)
    (hordinary : Tendsto (fun n => Q.primitive.model.withoutClocks (z n)) atTop (𝓝 c))
    (hq : Tendsto (fun n => (Q.certificate.layout (z n)).1) atTop (𝓝 q₀))
    (hq₀ : Q.certificate.threshold + 1 < q₀)
    (hgap : Tendsto (fun n => (Q.certificate.layout (z n)).2.1 -
      4 * (Q.certificate.layout (z n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (Q.certificate.layout (z n)).2.1 /
      (Q.certificate.layout (z n)).1) atTop atTop)
    (hc : let (_, _, δ, χ, e, d, v, η) := Q.certificate.layout c
      |δ| < Q.certificate.amplitude ∧ ‖χ‖ < Q.certificate.amplitude ∧
      ‖e‖ < Q.certificate.amplitude ∧ ‖d‖ < Q.certificate.amplitude ∧
      |v - S.stateCenter| < Q.certificate.inputRadius ∧
      ‖η - S.parameterCenter‖ < Q.certificate.parameterSlack) :
    Nonempty (LargeTerminalCallRoom Q.call z) := by
  let L := Q.certificate.layout
  let U : Set (Space (bDim S)) := {x |
    |(L x).2.2.1| < Q.certificate.amplitude ∧
    ‖(L x).2.2.2.1‖ < Q.certificate.amplitude ∧
    ‖(L x).2.2.2.2.1‖ < Q.certificate.amplitude ∧
    ‖(L x).2.2.2.2.2.1‖ < Q.certificate.amplitude ∧
    |(L x).2.2.2.2.2.2.1 - S.stateCenter| < Q.certificate.inputRadius ∧
    ‖(L x).2.2.2.2.2.2.2 - S.parameterCenter‖ < Q.certificate.parameterSlack}
  have hopen : IsOpen U :=
    (isOpen_lt L.continuous.snd.snd.fst.abs continuous_const).inter
      ((isOpen_lt L.continuous.snd.snd.snd.fst.norm continuous_const).inter
        ((isOpen_lt L.continuous.snd.snd.snd.snd.fst.norm continuous_const).inter
          ((isOpen_lt L.continuous.snd.snd.snd.snd.snd.fst.norm continuous_const).inter
            ((isOpen_lt (L.continuous.snd.snd.snd.snd.snd.snd.fst.sub continuous_const).abs
              continuous_const).inter
              (isOpen_lt (L.continuous.snd.snd.snd.snd.snd.snd.snd.sub continuous_const).norm
                continuous_const)))))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c hc
  refine ⟨{ ordinaryLimit := c
            radius := r
            radius_positive := hr
            ordinary_converges := hordinary
            constraintCount := 2
            coefficient := ![![(1 : ℝ), 0], ![-4, 1]]
            lower := ![Q.certificate.threshold, 0]
            admitted := ?_
            margin := ?_
            regime := ?_ }⟩
  · intro x hx hclock
    have hu := hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    have hlayout : L (Q.primitive.model.withoutClocks x) =
        (0, 0, (L x).2.2.1, (L x).2.2.2.1, (L x).2.2.2.2.1,
          (L x).2.2.2.2.2.1, (L x).2.2.2.2.2.2.1, (L x).2.2.2.2.2.2.2) :=
      L.apply_symm_apply _
    change |(L (Q.primitive.model.withoutClocks x)).2.2.1| < Q.certificate.amplitude ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.1‖ < Q.certificate.amplitude ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.2.1‖ < Q.certificate.amplitude ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.2.2.1‖ < Q.certificate.amplitude ∧
      |(L (Q.primitive.model.withoutClocks x)).2.2.2.2.2.2.1 - S.stateCenter| < Q.certificate.inputRadius ∧
      ‖(L (Q.primitive.model.withoutClocks x)).2.2.2.2.2.2.2 - S.parameterCenter‖ <
        Q.certificate.parameterSlack at hu
    rw [hlayout] at hu
    have h₀ := hclock (0 : Fin 2)
    have h₁ := hclock (1 : Fin 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero] at h₀ h₁
    change Q.certificate.threshold < (L x).1 at h₀
    change 0 < -4 * (L x).1 + (L x).2.1 at h₁
    apply (Q.certificate.admitted x).mpr
    change Q.certificate.threshold < (L x).1 ∧ 4 * (L x).1 < (L x).2.1 ∧ _
    exact ⟨h₀, by linarith only [h₁], hu⟩
  · intro i
    fin_cases i
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hq.eventually (eventually_ge_nhds hq₀)] with n hn
      change Q.certificate.threshold + 1 ≤ ∑ j : Fin 2, ![(1 : ℝ), 0] j *
        Q.call.primitive.model.clock j (Q.call.arguments (z n))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero]
      change Q.certificate.threshold + 1 ≤ (L (z n)).1
      exact hn
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hgap.eventually_ge_atTop 1] with n hn
      change 0 + 1 ≤ ∑ j : Fin 2, ![(-4 : ℝ), 1] j *
        Q.call.primitive.model.clock j (Q.call.arguments (z n))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      change 0 + 1 ≤ -4 * (L (z n)).1 + (L (z n)).2.1
      linarith only [hn]
  · change Tendsto (fun n => (L (z n)).2.1 / (L (z n)).1) atTop atTop ∧
      (Tendsto (fun n => (L (z n)).1) atTop atTop ∨
        ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto (fun n => (L (z n)).1) atTop (𝓝 q₀))
    exact ⟨hratio, Or.inr ⟨q₀, by linarith only [hq₀, Q.certificate.threshold_large], hq⟩⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
