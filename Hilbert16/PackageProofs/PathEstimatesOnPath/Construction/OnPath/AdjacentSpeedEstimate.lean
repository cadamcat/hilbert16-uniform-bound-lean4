import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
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
variable (CA : ℝ)
variable (C : ℝ)
variable (hJ : 1 ≤ J)
variable (hCA : 0 ≤ CA)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hCAC : CA ≤ C)
variable (H5 : ∀ u, S' < u → ∀ i (h : i.val + 1 < m),
        0 ≤ deriv (pathLog V q (succNode i h)) u ∧
        deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤
          CA * deriv (pathLog V q (succNode i h)) u)

include q S' CA C hJ hCA hC1 hC0 hCAC H5 in
theorem estimate_adjacent_speed : ∀ (i : Fin m) (h : i.val + 1 < m) u, S' < u →
    ((V.path q).rate i u - (V.path q).rate ⟨i.val + 1, h⟩ u) /
      ((V.path q).referenceLog i u - (V.path q).referenceLog ⟨i.val + 1, h⟩ u) ≤
        C * (V.path q).rate ⟨i.val + 1, h⟩ u :=
  fun i h u hu => by
    obtain ⟨a, b⟩ := H5 u hu i h
    rw [deriv_gapFun] at b
    exact b.trans (mul_le_mul_of_nonneg_right hCAC a)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
