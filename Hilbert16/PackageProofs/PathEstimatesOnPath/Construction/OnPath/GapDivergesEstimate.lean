import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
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
variable (KG : ℝ)
variable (PG : ℕ)
variable (hJ : 1 ≤ J)
variable (hKG : 0 ≤ KG)
variable (H2 : ∀ u, S' < u → ∀ i l, i < l →
        1 ≤ gapFun V q i l u ∧ JetsAt S KG PG (gapFun V q i l) u)
variable (H10 : ∀ u, S' < u → ∀ i l, i < l →
        gapFun V q i l u / 2 ≤ deriv (gapFun V q i l) u)

include q S' KG PG hJ hKG H2 H10 in
theorem estimate_gap_diverges : ∀ i j, i < j → Tendsto (fun u => (V.path q).referenceLog i u - (V.path q).referenceLog j u)
    atTop atTop :=
  fun i j hij => tendsto_of_deriv_ge (g := gapFun V q i j)
    (((gapFun_smooth q i j) 1).differentiable (by norm_num)) (s := S')
    (c := 1 / 2) (by norm_num) (fun u hu => by
      have a := H10 u hu i j hij
      have b := (H2 u hu i j hij).1
      linarith)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
