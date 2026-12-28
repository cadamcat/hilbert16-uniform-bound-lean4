import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Projections retaining ordinary and scale coordinates -/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Pull back retained coordinates through fixed finite coordinate maps. -/
def coordinatePullback {n m N M : ℕ} (ordinary : Fin n → Fin N) (scale : Fin m → Fin M) :
    Space (N + M) →L[ℝ] Space (n + m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Fin.append (fun i => x (Fin.castAdd M (ordinary i)))
      (fun i => x (Fin.natAdd N (scale i)))
    map_add' := by
      intro x y
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    map_smul' := by
      intro c x
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

@[simp] theorem coordinatePullback_append {n m N M : ℕ}
    (ordinary : Fin n → Fin N) (scale : Fin m → Fin M)
    (t : Space N) (z : Space M) :
    coordinatePullback ordinary scale (Fin.append t z) =
      Fin.append (t ∘ ordinary) (z ∘ scale) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [coordinatePullback]


end Hilbert16.PackageProofs.InsertLogarithm
