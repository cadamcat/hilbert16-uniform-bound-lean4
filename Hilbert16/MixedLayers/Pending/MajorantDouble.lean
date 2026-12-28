import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Doubling the rooms of an ordered-tree majorant
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- Proof sketch. Unfold `mixedTreeMajorant` and `OrderedMixedTree.mass`. Rewrite
`4 * (2 * inputRadius) = 2 * (4 * inputRadius)` and
`8 * (2 * amplitude) / R = 2 * (8 * amplitude / R)`; `mul_pow` splits off
`2 ^ T.inputCount` and, inside the product, `2 ^ additiveFastDegree (T.index e)`;
`Finset.prod_mul_distrib` and `Finset.prod_pow_eq_pow_sum` collect
`2 ^ ∑ e, additiveFastDegree (T.index e)`; `pow_add` and `ring` finish. -/
/-- Doubling both rooms multiplies the majorant by two to the mass. -/
theorem mixedTreeMajorant_double (S : MixedSpec) (amplitude inputRadius : ℝ)
    (T : OrderedMixedTree S) :
    mixedTreeMajorant S (2 * amplitude) (2 * inputRadius) T =
      2 ^ T.mass * mixedTreeMajorant S amplitude inputRadius T := by
  have hprod :
      ∏ e : Fin T.eventCount,
        (S.field.bound * (8 * (2 * amplitude) / S.profileRadius) ^
            additiveFastDegree (T.index e) *
          (2 / S.stateRadius) ^ (T.children e).length) =
        2 ^ (∑ e : Fin T.eventCount, additiveFastDegree (T.index e)) *
          ∏ e : Fin T.eventCount,
            (S.field.bound * (8 * amplitude / S.profileRadius) ^
                additiveFastDegree (T.index e) *
              (2 / S.stateRadius) ^ (T.children e).length) := by
    calc
      _ = ∏ e : Fin T.eventCount,
            (2 ^ additiveFastDegree (T.index e) *
              (S.field.bound * (8 * amplitude / S.profileRadius) ^
                  additiveFastDegree (T.index e) *
                (2 / S.stateRadius) ^ (T.children e).length)) := by
        apply Finset.prod_congr rfl
        intro e he
        rw [show 8 * (2 * amplitude) / S.profileRadius =
          2 * (8 * amplitude / S.profileRadius) by ring, mul_pow]
        ring
      _ = (∏ e : Fin T.eventCount, 2 ^ additiveFastDegree (T.index e)) *
            ∏ e : Fin T.eventCount,
              (S.field.bound * (8 * amplitude / S.profileRadius) ^
                  additiveFastDegree (T.index e) *
                (2 / S.stateRadius) ^ (T.children e).length) := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  unfold mixedTreeMajorant OrderedMixedTree.mass
  rw [show 4 * (2 * inputRadius) = 2 * (4 * inputRadius) by ring, mul_pow,
    hprod, pow_add]
  ring

end Hilbert16.MixedLayers
