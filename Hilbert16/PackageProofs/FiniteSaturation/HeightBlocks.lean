import Hilbert16.Blueprint.HeightSelection
import Mathlib.Topology.MetricSpace.Sequences
/-! # Finite height blocks in an ordered scale sequence -/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The original nodes in the height block of a reference scale. -/
def heightBlockRoots {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (reference : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => SameHeight A i reference)

@[simp] theorem mem_heightBlockRoots {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {reference i : Fin m} :
    i ∈ heightBlockRoots A reference ↔ SameHeight A i reference := by
  classical
  simp only [heightBlockRoots, Finset.mem_filter, Finset.mem_univ, true_and]

end Hilbert16.PackageProofs.FiniteSaturation
