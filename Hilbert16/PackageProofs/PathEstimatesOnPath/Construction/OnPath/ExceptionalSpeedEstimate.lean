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
variable (CS : ℝ)
variable (C : ℝ)
variable (hJ : 1 ≤ J)
variable (hCS : 0 ≤ CS)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hCSC : CS ≤ C)
variable (H7 : ∀ u, S' < u → ∀ i (_ : i.val + 1 < m), ∀ K', CS ≤ K' → 1 ≤ K' →
        K' < entering V q i →
          Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / K' ≤
            deriv (pathLog V q i) u)

include q S' CS C hJ hCS hC1 hC0 hCSC H7 in
theorem estimate_exceptional_speed : ∀ (j : Fin m) (h : 0 < j.val) u,
    S' < u → C < (V.path q).enteringExceptional j →
    Real.exp ((V.path q).enteringExceptional j) * Real.exp (u - (V.path q).anchor) / C ≤
      (V.path q).rate ⟨j.val - 1, by omega⟩ u :=
  fun j hj u hu hlt => by
    set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
    have h : i.val + 1 < m := by simp only [i]; omega
    have hent : (V.path q).enteringExceptional j = entering V q i := by
      unfold FreePath.enteringExceptional
      split
      · rfl
      · contradiction
    rw [hent] at hlt ⊢
    exact H7 u hu i h C hCSC hC1 hlt

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
