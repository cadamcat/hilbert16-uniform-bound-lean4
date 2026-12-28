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
variable (C : ℝ)
variable (PG : ℕ)
variable (PP : ℕ)
variable (hJ : 1 ≤ J)
variable (hKG : 0 ≤ KG)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hKGC : KG ≤ C)
variable (hPG : PG ≤ PP)
variable (H2 : ∀ u, S' < u → ∀ i l, i < l →
        1 ≤ gapFun V q i l u ∧ JetsAt S KG PG (gapFun V q i l) u)
variable (H10 : ∀ u, S' < u → ∀ i l, i < l →
        gapFun V q i l u / 2 ≤ deriv (gapFun V q i l) u)

variable (hS2 : 2 ≤ S)

include q S' KG C PG PP hJ hKG hC1 hC0 hKGC hPG H2 H10 hS2 in
theorem estimate_gaps : ∀ i j u, i < j → S' < u →
    ((V.path q).referenceLog i u - (V.path q).referenceLog j u) / 2 ≤ (V.path q).rate i u - (V.path q).rate j u ∧
    (V.path q).rate i u - (V.path q).rate j u ≤ C * ((V.path q).referenceLog i u - (V.path q).referenceLog j u) *
      (1 + Real.log ((V.path q).referenceLog i u - (V.path q).referenceLog j u)) ^ PP :=
  fun i j u hij hu => by
    have a := H10 u hu i j hij
    obtain ⟨b1, b2⟩ := H2 u hu i j hij
    have c := b2 1 le_rfl (by omega)
    rw [iteratedDeriv_one] at c
    rw [deriv_gapFun] at a c
    exact ⟨a, (le_abs_self _).trans (c.trans (bound_mono b1 hKGC hC0 hPG))⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
