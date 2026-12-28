import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Real and angular estimates far out on each selected path

The node and gap controls, valid sufficiently far out on each path, give
every field of the path estimates from a start depending on the path, with
constants, the modulus `E e^(-u/2)` and the exceptional moduli
`E_p exp(-e^u / 2)` common to all paths.
Source: 02-flags.tex:366–407,409–553,793–835.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]
variable {N : ℕ}


variable (q : ℕ)
variable (S' : ℝ)
variable (hJ : 1 ≤ J)
variable (H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u)
variable (H11 : ∀ u, S' < u → 0 < u)
variable (H12 : ∀ j u, S' < u → 0 < (V.path q).rate j u)

include q S' hJ H8 H11 H12 in
theorem estimate_positive : ∀ i u, S' < u → 1 < (V.path q).referenceLog i u ∧ 0 < (V.path q).rate i u :=
  fun i u hu =>
    ⟨lt_of_lt_of_le (Real.one_lt_exp_iff.2 (H11 u hu)) (H8 u hu i), H12 i u hu⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
