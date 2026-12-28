import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

private theorem fastMonomial_smul {n : ℕ} (lam : ℂ) (v : ComplexSpace n)
    (μ : Fin n → ℕ) :
    fastMonomial (lam • v) μ = lam ^ additiveFastDegree μ * fastMonomial v μ := by
  unfold fastMonomial additiveFastDegree
  calc
    _ = ∏ i : Fin n, (lam ^ μ i) * (v i ^ μ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    _ = (∏ i : Fin n, lam ^ μ i) * ∏ i : Fin n, v i ^ μ i := by
      rw [Finset.prod_mul_distrib]
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]

/- Proof sketch. `OrderedMixedTree.weight`: the factors `x.2.2.1 ^ inputCount` and `mixedEventCoefficient S μ arity x`
read only `x.2.2.1` and `x.2.2.2` (unfold: the profile Taylor coefficient of the field at the state and parameter
coordinates), so they are unchanged; `fastMonomial (Fin.append (λ • x.1) (λ • x.2.1)) μ = ∏ i, (λ * v i) ^ μ i =
λ ^ (∑ i, μ i) * fastMonomial v μ` (`Fin.append` of scalings is the scaling of `Fin.append`, `mul_pow`,
`Finset.prod_mul_distrib`, `Finset.prod_pow_eq_pow_sum`); multiply over the events (`Finset.prod_mul_distrib`,
`Finset.prod_pow_eq_pow_sum`, `additiveFastDegree`). -/
/-- The tree weights are homogeneous in the fast coordinates of degree the total fast degree. -/
theorem mixedTree_weight_scale (T : OrderedMixedTree S) (lam : ℂ) (x : MixedCoefficientPoint S) :
    T.weight (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) =
      lam ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := by
  classical
  change x.2.2.1 ^ T.inputCount *
      (∏ p : Fin T.eventCount,
        mixedEventCoefficient S (T.index p) (T.children p).length
            (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) *
          fastMonomial (Fin.append (lam • x.1) (lam • x.2.1)) (T.index p)) =
    lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
      (x.2.2.1 ^ T.inputCount *
        (∏ p : Fin T.eventCount,
          mixedEventCoefficient S (T.index p) (T.children p).length x *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p)) )
  have happend : Fin.append (lam • x.1) (lam • x.2.1) =
      lam • Fin.append x.1 x.2.1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
  have hcoeff (p : Fin T.eventCount) :
      mixedEventCoefficient S (T.index p) (T.children p).length
          (lam • x.1, lam • x.2.1, x.2.2.1, x.2.2.2) =
        mixedEventCoefficient S (T.index p) (T.children p).length x := rfl
  have hprod :
      (∏ p : Fin T.eventCount,
        mixedEventCoefficient S (T.index p) (T.children p).length x *
          (lam ^ additiveFastDegree (T.index p) *
            fastMonomial (Fin.append x.1 x.2.1) (T.index p))) =
        lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
          ∏ p : Fin T.eventCount,
            mixedEventCoefficient S (T.index p) (T.children p).length x *
              fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
    calc
      _ = ∏ p : Fin T.eventCount,
            (lam ^ additiveFastDegree (T.index p)) *
              (mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        ring
      _ = (∏ p : Fin T.eventCount, lam ^ additiveFastDegree (T.index p)) *
            ∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ = x.2.2.1 ^ T.inputCount *
          (∏ p : Fin T.eventCount,
            mixedEventCoefficient S (T.index p) (T.children p).length x *
              (lam ^ additiveFastDegree (T.index p) *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [hcoeff p, happend, fastMonomial_smul]
    _ = x.2.2.1 ^ T.inputCount *
          (lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
            ∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p)) := by
      rw [hprod]
    _ = lam ^ (∑ p : Fin T.eventCount, additiveFastDegree (T.index p)) *
          (x.2.2.1 ^ T.inputCount *
            (∏ p : Fin T.eventCount,
              mixedEventCoefficient S (T.index p) (T.children p).length x *
                fastMonomial (Fin.append x.1 x.2.1) (T.index p))) := by
      ring

end Hilbert16.MixedLayers
