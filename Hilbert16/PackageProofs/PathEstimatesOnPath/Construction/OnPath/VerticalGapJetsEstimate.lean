import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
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
variable (KW : ℝ)
variable (W : ℝ)
variable (C : ℝ)
variable (PW : ℕ)
variable (PP : ℕ)
variable (hW0 : 0 < W)
variable (hJ : 1 ≤ J)
variable (hS2 : 2 ≤ S)
variable (hKW : 0 ≤ KW)
variable (hC1 : 1 ≤ C)
variable (hC0 : 0 ≤ C)
variable (hKWC : KW ≤ C)
variable (hPW : PW ≤ PP)
variable (H4 : ∀ u, S' < u → ∀ i l, i < l → 1 ≤ gapFun V q i l u ∧ ∀ sign j, j ≤ i →
        VJ S (KW * gapFun V q i l u * plog PW (gapFun V q i l u))
          (vgap V q sign j i l u) (segOf V q j u))
variable (hsetup : ∀ {j i : Fin m} {z : ℂ}, j ≤ i →
        z ∈ angularRange (V.path q) j V.width S' →
        startOf V q < z.re ∧ z.im ∈ segOf V q j z.re ∧ 0 < (V.path q).rate j z.re ∧
          0 < deriv (pathLog V q i) z.re ∧
          |z.im| * deriv (pathLog V q i) z.re ≤ W ∧ S' < z.re)

include q S' KW W C PW PP hW0 hJ hS2 hKW hC1 hC0 hKWC hPW H4 hsetup in
theorem estimate_vertical_gap_jets : ∀ sign j i l r z, j ≤ i → i < l → 1 ≤ r → r ≤ 2 →
    z ∈ angularRange (V.path q) j V.width S' →
    ‖realJet r (fun v => ((V.determination q) sign j).logarithm i ((z.re : ℂ) + Complex.I * v) -
      ((V.determination q) sign j).logarithm l ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
      C * ((V.path q).referenceLog i z.re - (V.path q).referenceLog l z.re) *
        (1 + Real.log ((V.path q).referenceLog i z.re - (V.path q).referenceLog l z.re)) ^ PP :=
  fun sign j i l r z hji hil hr0 hr2 hz => by
    obtain ⟨hu, hw, _, _, _, hu'⟩ := hsetup hji hz
    obtain ⟨hg1, hv⟩ := H4 z.re hu' i l hil
    have hb := hv sign j hji z.im hw r (by omega) (hr2.trans hS2)
    rw [realJet_eq_iteratedDeriv]
    change ‖iteratedDeriv r (vgap V q sign j i l z.re) z.im‖ ≤
      C * gapFun V q i l z.re * plog PP (gapFun V q i l z.re)
    exact hb.trans (bound_mono hg1 hKWC hC0 hPW)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
