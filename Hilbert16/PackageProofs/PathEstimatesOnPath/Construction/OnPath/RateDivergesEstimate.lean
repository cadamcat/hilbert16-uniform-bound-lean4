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
variable (H9 : ∀ u, S' < u → ∀ i, pathLog V q i u / 2 ≤ deriv (pathLog V q i) u)

include q S' hJ H8 H9 in
theorem estimate_rate_diverges : ∀ i, Tendsto ((V.path q).rate i) atTop atTop :=
  fun i => tendsto_atTop_mono' _
    ((eventually_gt_atTop S').mono fun u hu => by
      have h8 := H8 u hu i
      have h9 := H9 u hu i
      show Real.exp u / 2 ≤ deriv (pathLog V q i) u
      linarith) (Real.tendsto_exp_atTop.atTop_div_const two_pos)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
