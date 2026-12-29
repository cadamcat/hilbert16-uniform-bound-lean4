import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.Blueprint.FlagCalculus.PathsData
/-!
# Height blocks, leading children and cap ownership

Elementary structure of a selected flag sequence: height comparability is an
equivalence relation with consecutive classes, a dependent node and its
leading child have the same height, and in a saturated sequence the free
nodes between the last dependent node of a block and its leading child are
exactly the nodes owning a cap, with a unique owner.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-! ### Leading children -/

theorem exists_leadingChild {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∃ j, LeadingChild F i j := by
  obtain ⟨j, hij, hpos, hzero⟩ := F.leading i hi
  exact ⟨j, hi, hij, hpos, hzero⟩

/-- The leading child of a dependent node. -/
def leadingOf (i : Fin m) (hi : i ∉ Set.range F.freeNode) : Fin m :=
  (exists_leadingChild hi).choose

theorem leadingChild_leadingOf {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    LeadingChild F i (leadingOf i hi) :=
  (exists_leadingChild hi).choose_spec

/-! ### Scale comparisons along a selected sequence -/

variable (A : FlagSequence F)

/-! ### Saturated blocks -/

variable {A}

end Hilbert16.PackageProofs.PathEstimates
