import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The retained transformation at the inner endpoint at dummy charge zero -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The inner right profiles vanish at dummy charge `0`, since every right weight is positive. -/
private lemma innerRightProfilesB_zero (S : AdditiveBSpec) (q Q : ℂ) (d : ComplexSpace S.right.count) :
    innerRightProfilesB S q Q d 0 = 0 := by
  funext j
  simp [innerRightProfilesB, (S.right.positive j).ne']

/-- A monomial in the zero fast profile is the indicator of the zero multi-index. -/
private lemma fastMonomial_zero {k : ℕ} (n : Fin k → ℕ) :
    fastMonomial (0 : ComplexSpace k) n = if n = 0 then 1 else 0 := by
  unfold fastMonomial
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have hi' : n i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi')

/-- The zero right multi-index belongs to every dummy right index set. -/
private lemma zero_mem_dummyRightIndices (S : AdditiveBSpec) (K : ℕ) :
    (0 : Fin S.right.count → ℕ) ∈ dummyRightIndices S K := by
  unfold dummyRightIndices
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
    funext i
    simp
  · simp

/-- At dummy charge `0` the retained transformation at the inner endpoint is the pure-left transformation (the fixed-right tail of
index `0` with the left amplitudes as fast variables).
Proof sketch. At `P = 0` the inner right profiles vanish (`innerRightProfilesB … 0 = 0`: every right weight is positive,
`ChargeList.positive`), so `fastMonomial 0 n = [n = 0]`. In `retainedTransform`: the left-tail sum is `∑_{m} T.leftTail true m … x 0 · e^m` and
`T.leftTail true m … x 0 = t_{m,0}(x)` (`T.left_tail_sum` at `H = 0`: only `n = 0` survives); the right-tail sum is `T.rightTail true 0 … x e`
(only `n = 0`, which lies in `dummyRightIndices S K`); the double sum is `∑_m t_{m,0}(x) e^m`, which cancels the left-tail sum. Here `x` is in the
parameter domain and `‖e‖ < T.fastRadius` (hypotheses), as `left_tail_sum` and `right_tail_sum` require. Source: `06-additive.tex:1160–1166`. -/
theorem innerTransformB_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool)
    {q₀ R : ℝ} (hq₀ : T.geometry.threshold < q₀) (hR : 4 * q₀ < R) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ)
    (hx : passagePointB S q Q q y u ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius upper q₀ R)
    (he : ‖y.2.2.1‖ < T.fastRadius) :
    innerTransformB T K upper q₀ R q Q y 0 u = T.rightTail true 0 upper q₀ R (passagePointB S q Q q y u) y.2.2.1 := by
  set x : AdditiveBPoint S := passagePointB S q Q q y u
  set E : ComplexSpace S.left.count := y.2.2.1
  have _ : ‖E‖ < T.fastRadius := he
  have hH : innerRightProfilesB S q Q y.2.2.2.1 0 = 0 :=
    innerRightProfilesB_zero S q Q y.2.2.2.1
  have h0_lt : ‖(0 : ComplexSpace S.right.count)‖ < T.fastRadius := by
    simpa using T.fastRadius_positive
  have h0_mem : (0 : Fin S.right.count → ℕ) ∈ dummyRightIndices S K :=
    zero_mem_dummyRightIndices S K
  have hleft_eq : ∀ m : Fin S.left.count → ℕ,
      T.leftTail true m upper q₀ R x 0 =
        T.transformCoefficient upper q₀ R (Fin.append m 0) x := by
    intro m
    have hs := T.left_tail_sum true m upper q₀ R x 0 hq₀ hR hx h0_lt
    change HasSum
      (fun n : Fin S.right.count → ℕ =>
        T.transformCoefficient upper q₀ R (Fin.append m n) x * fastMonomial 0 n)
      (T.leftTail true m upper q₀ R x 0) at hs
    have hcongr : (fun n : Fin S.right.count → ℕ =>
        T.transformCoefficient upper q₀ R (Fin.append m n) x * fastMonomial 0 n) =
        fun n => if n = 0 then T.transformCoefficient upper q₀ R (Fin.append m 0) x else 0 := by
      funext n
      rw [fastMonomial_zero]
      split_ifs with hn
      · subst hn
        simp
      · simp
    rw [hcongr] at hs
    exact hs.unique (hasSum_ite_eq 0 _)
  have hsumR : ∑ n ∈ dummyRightIndices S K,
      T.rightTail true n upper q₀ R x E * fastMonomial (0 : ComplexSpace S.right.count) n =
      T.rightTail true 0 upper q₀ R x E := by
    have hcongr : ∀ n ∈ dummyRightIndices S K,
        T.rightTail true n upper q₀ R x E * fastMonomial (0 : ComplexSpace S.right.count) n =
        if n = 0 then T.rightTail true 0 upper q₀ R x E else 0 := by
      intro n _
      rw [fastMonomial_zero]
      split_ifs with hn
      · subst hn
        simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _ _]
    simp [h0_mem]
  have hsumD : ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.transformCoefficient upper q₀ R (Fin.append m n) x * fastMonomial E m *
        fastMonomial (0 : ComplexSpace S.right.count) n =
      ∑ m ∈ dummyLeftIndices S K,
        T.transformCoefficient upper q₀ R (Fin.append m 0) x * fastMonomial E m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∀ n ∈ dummyRightIndices S K,
        T.transformCoefficient upper q₀ R (Fin.append m n) x * fastMonomial E m *
          fastMonomial (0 : ComplexSpace S.right.count) n =
        if n = 0 then
          T.transformCoefficient upper q₀ R (Fin.append m 0) x * fastMonomial E m
        else 0 := by
      intro n _
      rw [fastMonomial_zero]
      split_ifs with hn
      · subst hn
        simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _ _]
    simp [h0_mem]
  unfold innerTransformB
  rw [hH]
  have hx_def : x = passagePointB S q Q q y u := rfl
  have hE_def : E = y.2.2.1 := rfl
  rw [← hx_def, ← hE_def]
  unfold retainedTransform
  simp_rw [hleft_eq]
  rw [hsumR, hsumD]
  exact add_sub_cancel_left _ _

end Hilbert16.AdditiveB
