import Hilbert16.Blueprint.FlagGeometry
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

end Hilbert16.PackageProofs.OrdinaryPromotion
