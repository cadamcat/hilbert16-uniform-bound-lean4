import Hilbert16.PackageProofs.FiniteSaturation.HeightBlocks
/-!
# Progress through the dependent height blocks

A processed barrier records the blocks whose dependent/free cuts are already
established. Resolving the first remaining block preserves those cuts and
strictly reduces the finite set of dependent nodes still to be processed.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A dependent node below the processed blocks. With no barrier all dependent
nodes remain to be processed. Source: 02-flags.tex:132–156. -/
def UnprocessedDependent {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) (i : Fin m) : Prop :=
  i ∉ Set.range F.freeNode ∧ match barrier with
    | none => True
    | some p => p < i ∧ ¬ SameHeight A p i

/-- The actual finite set used as the outer termination measure. -/
def unprocessedDependents {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (barrier : Option (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (UnprocessedDependent A barrier)

@[simp] theorem mem_unprocessedDependents {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {barrier : Option (Fin m)} {i : Fin m} :
    i ∈ unprocessedDependents A barrier ↔ UnprocessedDependent A barrier i := by
  classical
  simp only [unprocessedDependents, Finset.mem_filter, Finset.mem_univ, true_and]

end Hilbert16.PackageProofs.FiniteSaturation
