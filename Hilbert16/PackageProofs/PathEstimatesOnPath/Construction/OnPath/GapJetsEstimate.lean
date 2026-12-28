import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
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
variable (hNS : N ≤ S)
variable (hKG : 0 ≤ KG)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hKGC : KG ≤ C)
variable (hPG : PG ≤ PP)
variable (H2 : ∀ u, S' < u → ∀ i l, i < l →
        1 ≤ gapFun V q i l u ∧ JetsAt S KG PG (gapFun V q i l) u)

include q S' KG C PG PP hJ hNS hKG hC1 hC0 hKGC hPG H2 in
theorem estimate_gap_jets : ∀ i j r u, i < j → 0 < r → r ≤ N → S' < u →
    ‖realJet r (fun v => (((V.path q).referenceLog i v - (V.path q).referenceLog j v : ℝ) : ℂ)) u‖ ≤
      C * ((V.path q).referenceLog i u - (V.path q).referenceLog j u) *
        (1 + Real.log ((V.path q).referenceLog i u - (V.path q).referenceLog j u)) ^ PP :=
  fun i j r u hij hr hrN hu => by
    obtain ⟨h1, hj⟩ := H2 u hu i j hij
    refine (le_of_eq (congrArg norm (realJet_ofReal (gapFun_smooth q i j) r u))).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hj r hr (hrN.trans hNS)).trans (bound_mono h1 hKGC hC0 hPG)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
