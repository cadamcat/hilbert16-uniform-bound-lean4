import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.InsertLogarithm.LogRelations
/-!
# Converting a free scale into a dependent scale

An exact triangular logarithmic relation replaces one free node while
preserving every other free node and every old dependent relation.
-/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The old free nodes other than the node being converted. -/
def convertedFreeSet {m k : ℕ} (F : FlagSignature m k) (anchor : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => i ∈ Set.range F.freeNode ∧ i ≠ anchor)

/-- Replace precisely one free row by its new triangular relation. -/
def convertedSignature {m k : ℕ} (F : FlagSignature m k) (anchor : Fin m)
    (hfree : anchor ∈ Set.range F.freeNode) (c : Space m)
    (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0) :
    FlagSignature m (convertedFreeSet F anchor).card := by
  classical
  apply signatureOfFreeSet (convertedFreeSet F anchor) (Function.update F.coefficient anchor c)
  · intro i j hji
    by_cases hi : i = anchor
    · subst i
      obtain ⟨first, hfirst, _, hbefore⟩ := hlead
      simpa only [Function.update_self] using hbefore j (hji.trans_lt hfirst)
    · simpa only [Function.update_of_ne hi] using F.triangular i j hji
  · intro i hi
    by_cases hia : i = anchor
    · subst i
      simpa only [Function.update_self] using hlead
    · have hnotfree : i ∉ Set.range F.freeNode := by
        intro hf
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf, hia⟩)
      simpa only [Function.update_of_ne hia] using F.leading i hnotfree

@[simp] theorem convertedSignature_coefficient {m k : ℕ} (F : FlagSignature m k)
    (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m) (hlead) :
    (convertedSignature F anchor hfree c hlead).coefficient = Function.update F.coefficient anchor c := rfl

@[simp] theorem convertedSignature_free {m k : ℕ} (F : FlagSignature m k)
    (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m) (hlead)
    (i : Fin m) : i ∈ Set.range (convertedSignature F anchor hfree c hlead).freeNode ↔
      i ∈ Set.range F.freeNode ∧ i ≠ anchor := by
  classical
  change i ∈ Set.range ((convertedFreeSet F anchor).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  simp only [Finset.mem_coe, convertedFreeSet, Finset.mem_filter, Finset.mem_univ, true_and]


end Hilbert16.PackageProofs.InsertLogarithm
