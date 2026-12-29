import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Mathlib.Data.Real.Basic
/-!
# Real formulas of the selected paths

On the forward range after `anchor - B`, the real logarithms of a controlled
variation of the explicit paths are given by the continuation rules at free
nodes and by the triangular relations with the varied backgrounds at
dependent nodes.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

/-- Variations whose angular ranges are controlled from the first member on.
Every individual member of general variations is a member of such variations of
the explicit paths from the member `first` on (`shiftVariations`). -/
class FirstZero {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) : Prop where
  first_eq : V.first = 0

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J)

section Formulas

variable {q : ℕ} {l : Fin k} {u : ℝ}

end Formulas

/-! ### Transfer of derivatives through identities on the range -/

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
