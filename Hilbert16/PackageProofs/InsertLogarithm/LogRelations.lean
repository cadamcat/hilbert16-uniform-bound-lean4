import Mathlib.Data.Finset.Sort
import Hilbert16.Blueprint.FlagGeometry
import Mathlib.Algebra.BigOperators.Field
/-!
# Leading terms of exact logarithmic relations

An affine expression for a scale logarithm has a positive first coefficient,
and its first nonzero term occurs strictly after the scale being represented.
-/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Enumerate a prescribed finite set of free nodes in their original order. -/
def signatureOfFreeSet {m : ℕ} (free : Finset (Fin m)) (c : Fin m → Fin m → ℝ)
    (htriangular : ∀ i j, j ≤ i → c i j = 0)
    (hleading : ∀ i, i ∉ free → ∃ j, i < j ∧ 0 < c i j ∧ ∀ l, l < j → c i l = 0) :
    FlagSignature m free.card where
  freeNode := free.orderEmbOfFin rfl
  coefficient := c
  triangular := htriangular
  leading := by simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hleading

@[simp] theorem signatureOfFreeSet_range {m : ℕ} (free : Finset (Fin m))
    (c : Fin m → Fin m → ℝ) (ht hl) :
    Set.range (signatureOfFreeSet free c ht hl).freeNode = (free : Set (Fin m)) :=
  Finset.range_orderEmbOfFin free rfl

end Hilbert16.PackageProofs.InsertLogarithm
