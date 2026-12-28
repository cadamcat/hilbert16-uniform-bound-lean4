import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.EventCoefficientCauchy
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Cauchy bounds for ordered tree weights
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma norm_inputPower_le (S : MixedSpec) {inputRadius : ℝ}
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : ‖x.2.2.1 - (S.stateCenter : ℂ)‖ ≤ 4 * inputRadius) :
    ‖x.2.2.1 ^ T.inputCount‖ ≤ (4 * inputRadius) ^ T.inputCount := by
  by_cases h0 : T.inputCount = 0
  · simp [h0]
  · have hd : S.damped = true := by
      by_contra hc
      have hf : S.damped = false := Bool.eq_false_iff.mpr hc
      have hall : ∀ parent, (T.children parent).count none = 0 := by
        intro parent
        exact List.count_eq_zero_of_not_mem (T.no_undamped_input hf parent)
      have hcnt : T.inputCount = 0 := by
        dsimp [OrderedMixedTree.inputCount]
        simp [hall]
      exact h0 hcnt
    have hc : S.stateCenter = 0 := S.damped_center hd
    have hx0 : ‖x.2.2.1‖ ≤ 4 * inputRadius := by
      simpa [hc] using hx
    rw [norm_pow]
    have : 0 ≤ ‖x.2.2.1‖ := norm_nonneg _
    gcongr

private lemma norm_fastMonomial_le (S : MixedSpec) {amplitude : ℝ}
    (μ : MixedFastIndex S) (x : MixedCoefficientPoint S)
    (hx1 : ‖x.1‖ ≤ 4 * amplitude) (hx2 : ‖x.2.1‖ ≤ 4 * amplitude) :
    ‖fastMonomial (Fin.append x.1 x.2.1) μ‖ ≤ (4 * amplitude) ^ additiveFastDegree μ := by
  dsimp [fastMonomial, additiveFastDegree]
  rw [norm_prod]
  have h_le : ∀ i, ‖(Fin.append x.1 x.2.1 : ComplexSpace (S.left.count + S.right.count)) i‖ ≤ 4 * amplitude := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (norm_le_pi_norm x.1 j).trans hx1
    · rw [Fin.append_right]
      exact (norm_le_pi_norm x.2.1 j).trans hx2
  calc
    ∏ i, ‖Fin.append x.1 x.2.1 i ^ μ i‖ = ∏ i, ‖Fin.append x.1 x.2.1 i‖ ^ μ i := by
      simp only [norm_pow]
    _ ≤ ∏ i : Fin (S.left.count + S.right.count), (4 * amplitude) ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · exact pow_nonneg (norm_nonneg _) _
      · have : 0 ≤ ‖Fin.append x.1 x.2.1 i‖ := norm_nonneg _
        have := h_le i
        gcongr
    _ = (4 * amplitude) ^ (∑ i, μ i) := by
      rw [← Finset.prod_pow_eq_pow_sum]

private lemma norm_eventTerm_le (S : MixedSpec) (amplitude : ℝ)
    (μ : MixedFastIndex S) (arity : ℕ) (x : MixedCoefficientPoint S)
    (hx1 : ‖x.1‖ ≤ 4 * amplitude) (hx2 : ‖x.2.1‖ ≤ 4 * amplitude)
    (h_coeff : ‖mixedEventCoefficient S μ arity x‖ ≤
      S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity) :
    ‖mixedEventCoefficient S μ arity x * fastMonomial (Fin.append x.1 x.2.1) μ‖ ≤
      S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity := by
  have hm := norm_fastMonomial_le S μ x hx1 hx2
  have hb : 0 ≤ S.field.bound := S.field.bound_positive.le
  have hp : 0 ≤ S.profileRadius := S.profileRadius_positive.le
  have hs : 0 ≤ S.stateRadius := S.stateRadius_positive.le
  have hpos : 0 ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity := by
    positivity
  rw [norm_mul]
  have hprod : ‖mixedEventCoefficient S μ arity x‖ * ‖fastMonomial (Fin.append x.1 x.2.1) μ‖ ≤
      (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity) *
        (4 * amplitude) ^ additiveFastDegree μ := by
    exact mul_le_mul h_coeff hm (norm_nonneg _) hpos
  have heq : (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity) *
        (4 * amplitude) ^ additiveFastDegree μ =
      S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity := by
    have hpow : (2 / S.profileRadius) ^ additiveFastDegree μ * (4 * amplitude) ^ additiveFastDegree μ =
        (8 * amplitude / S.profileRadius) ^ additiveFastDegree μ := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      (S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity) *
        (4 * amplitude) ^ additiveFastDegree μ
        = S.field.bound * ((2 / S.profileRadius) ^ additiveFastDegree μ * (4 * amplitude) ^ additiveFastDegree μ) *
          (2 / S.stateRadius) ^ arity := by ring
      _ = S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree μ * (2 / S.stateRadius) ^ arity := by
        rw [hpow]
  exact hprod.trans_eq heq


/- Proof sketch. On the box, `‖x.1‖, ‖x.2.1‖ < 4 * amplitude < profileRadius / 4`,
`‖x.2.2.1 - stateCenter‖ < stateRadius / 4` and the parameter is within
`parameterRadius / 4`. For each event, the function of the Taylor variables
`y ↦ S.field.value (...)` is analytic and bounded by `S.field.bound` on the closed
polydisk with fast radii `profileRadius / 2` and state radius `stateRadius / 2`
(by `S.larger_room`; in the damped case the expansion state is `0 = stateCenter`
by `S.damped_center`). The polydisk Cauchy estimate gives
`‖mixedEventCoefficient S μ l x‖ ≤ bound * (2 / profileRadius) ^ |μ| * (2 / stateRadius) ^ l`.
The amplitude monomial is at most `(4 * amplitude) ^ |μ|` (Pi sup norm), and
`‖x.2.2.1‖ ^ inputCount ≤ (4 * inputRadius) ^ inputCount` (undamped trees have
no input leaves; damped specs have center `0`). Multiply over events. -/
/-- Every ordered tree weight is bounded by its explicit majorant on the room.
Source: `08-mixed.tex:363–382`. -/
theorem mixedTree_weight_le_majorant (S : MixedSpec) {amplitude inputRadius parameterRadius : ℝ}
    (ha : 0 < amplitude) (ha' : 16 * amplitude < S.profileRadius)
    (hi : 0 < inputRadius) (hi' : 16 * inputRadius < S.stateRadius)
    (hp : 0 < parameterRadius) (hp' : 16 * parameterRadius < S.parameterRadius)
    (T : OrderedMixedTree S) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)) :
    ‖T.weight x‖ * (1 + 4 / S.fastLower) ^ T.eventCount ≤
      mixedTreeMajorant S amplitude inputRadius T := by
  have hb := S.field.bound_positive.le
  have hf := S.fastLower_positive.le
  have hpr := S.profileRadius_positive.le
  have hs := S.stateRadius_positive.le
  have h_event : ∀ e : Fin T.eventCount,
      ‖mixedEventCoefficient S (T.index e) (T.children e).length x‖ ≤
        S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree (T.index e) *
          (2 / S.stateRadius) ^ (T.children e).length := fun e =>
    mixedEventCoefficient_norm_le S ha ha' hi hi' hp hp' (T.index e) (T.children e).length x hx
  have h_weight : ‖T.weight x‖ ≤ (4 * inputRadius) ^ T.inputCount *
      ∏ e, (S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e) *
        (2 / S.stateRadius) ^ (T.children e).length) := by
    dsimp [OrderedMixedTree.weight]
    rw [norm_mul, norm_prod]
    have hprod_nonneg : 0 ≤ ∏ e, ‖mixedEventCoefficient S (T.index e) (T.children e).length x *
        fastMonomial (Fin.append x.1 x.2.1) (T.index e)‖ := by
      exact Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h4i : 0 ≤ (4 * inputRadius) ^ T.inputCount := by positivity
    refine mul_le_mul (norm_inputPower_le S T x hx.2.2.1.le) ?_ hprod_nonneg h4i
    refine Finset.prod_le_prod₀ (fun e _ => norm_nonneg _) (fun e _ => ?_)
    exact norm_eventTerm_le S amplitude (T.index e) (T.children e).length x hx.1.le hx.2.1.le (h_event e)
  have h_factor : 0 ≤ (1 + 4 / S.fastLower) ^ T.eventCount := by positivity
  have h_mul := mul_le_mul_of_nonneg_right h_weight h_factor
  unfold mixedTreeMajorant
  calc
    ‖T.weight x‖ * (1 + 4 / S.fastLower) ^ T.eventCount ≤
      ((4 * inputRadius) ^ T.inputCount *
        ∏ e, (S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e) *
          (2 / S.stateRadius) ^ (T.children e).length)) * (1 + 4 / S.fastLower) ^ T.eventCount := h_mul
    _ = (4 * inputRadius) ^ T.inputCount * (1 + 4 / S.fastLower) ^ T.eventCount *
        ∏ e, (S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e) *
          (2 / S.stateRadius) ^ (T.children e).length) := by ring

end Hilbert16.MixedLayers
