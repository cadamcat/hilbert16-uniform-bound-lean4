import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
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
variable (KJ : ℝ)
variable (C : ℝ)
variable (PJ : ℕ)
variable (PP : ℕ)
variable (hJ : 1 ≤ J)
variable (hNS : N ≤ S)
variable (hKJ : 0 ≤ KJ)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hKJC : KJ ≤ C)
variable (hPJ : PJ ≤ PP)
variable (H1 : ∀ u, S' < u → ∀ i,
        1 ≤ pathLog V q i u ∧ JetsAt S KJ PJ (pathLog V q i) u)

include q S' KJ C PJ PP hJ hNS hKJ hC1 hC0 hKJC hPJ H1 in
theorem estimate_jets : ∀ i r u, 0 < r → r ≤ N → S' < u →
    ‖realJet r (fun v => ((V.path q).referenceLog i v : ℂ)) u‖ ≤
      C * (V.path q).referenceLog i u * (1 + Real.log ((V.path q).referenceLog i u)) ^ PP :=
  fun i r u hr hrN hu => by
    obtain ⟨h1, hj⟩ := H1 u hu i
    refine (le_of_eq (congrArg norm (realJet_ofReal (pathLog_smooth V q i) r u))).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hj r hr (hrN.trans hNS)).trans (bound_mono h1 hKJC hC0 hPJ)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
