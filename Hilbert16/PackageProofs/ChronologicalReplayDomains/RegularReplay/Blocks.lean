import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
/-!
# Source and unknown blocks

The coordinates of `ℝ^(n+p)` split into a source block and an unknown block.
The block projections and inclusions are continuous linear maps of norm at
most one for the sup norm.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplayAux

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p : ℕ}

/-- Inclusion of the source block. -/
def srcIncl (n p : ℕ) : Space n →L[ℝ] Space (n + p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => Fin.append a (0 : Space p)
      map_add' := fun a b => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

/-- Inclusion of the unknown block. -/
def unkIncl (n p : ℕ) : Space p →L[ℝ] Space (n + p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => Fin.append (0 : Space n) b
      map_add' := fun a b => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

/-- Projection to the source block. -/
def srcProj (n p : ℕ) : Space (n + p) →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd p j)

/-- Projection to the unknown block. -/
def unkProj (n p : ℕ) : Space (n + p) →L[ℝ] Space p :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd n j)

@[simp] theorem srcIncl_apply (a : Space n) : srcIncl n p a = Fin.append a (0 : Space p) := rfl
@[simp] theorem unkIncl_apply (b : Space p) : unkIncl n p b = Fin.append (0 : Space n) b := rfl
@[simp] theorem srcProj_apply (z : Space (n + p)) : srcProj n p z = sourceBlock z := rfl
@[simp] theorem unkProj_apply (z : Space (n + p)) : unkProj n p z = unknownBlock z := rfl

@[simp] theorem sourceBlock_append (a : Space n) (b : Space p) :
    sourceBlock (Fin.append a b) = a := by
  funext j; simp [sourceBlock]

@[simp] theorem unknownBlock_append (a : Space n) (b : Space p) :
    unknownBlock (Fin.append a b) = b := by
  funext j; simp [unknownBlock]

end Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplayAux
