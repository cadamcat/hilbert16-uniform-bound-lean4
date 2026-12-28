import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# Zero extension of large-scale exponents

An order embedding retains the first nonzero exponent. New scale slots have
zero coefficient, and finite affine sums retain their actual values.
-/

noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Extend the old coefficient vector by zero at every new scale slot. -/
def extendScaleCoefficient {m M : ℕ} (e : Fin m ↪o Fin M) (c : Space m) : Space M :=
  fun j => ∑ i, if e i = j then c i else 0

@[simp] theorem extendScaleCoefficient_old {m M : ℕ} (e : Fin m ↪o Fin M)
    (c : Space m) (i : Fin m) : extendScaleCoefficient e c (e i) = c i := by
  classical
  simp [extendScaleCoefficient, e.injective.eq_iff]

/-- No new scale slot contributes to the retained exponent. -/
theorem extendScaleCoefficient_new {m M : ℕ} (e : Fin m ↪o Fin M)
    (c : Space m) (j : Fin M) (hj : j ∉ Set.range e) :
    extendScaleCoefficient e c j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  simp only [show e i ≠ j from fun h => hj ⟨i, h⟩, ite_false]

/-- Zero extension preserves vanishing at every slot before the embedded
first nonzero coefficient. -/
theorem extendScaleCoefficient_before {m M : ℕ} (e : Fin m ↪o Fin M)
    (c : Space m) (first : Fin m) (hbefore : ∀ i, i < first → c i = 0)
    (j : Fin M) (hj : j < e first) : extendScaleCoefficient e c j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · apply hbefore i
    apply e.lt_iff_lt.mp
    simpa only [hi] using hj
  · rfl

/-- The finite affine sum of zero-extended coefficients is the same sum on
the actual embedded old scale values. -/
theorem extendScaleCoefficient_sum {m M : ℕ} (e : Fin m ↪o Fin M)
    (c : Space m) (z : Space M) :
    (∑ j, extendScaleCoefficient e c j * z j) = ∑ i, c i * z (e i) := by
  classical
  simp only [extendScaleCoefficient, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end Hilbert16.PackageProofs.OrdinaryPromotion
