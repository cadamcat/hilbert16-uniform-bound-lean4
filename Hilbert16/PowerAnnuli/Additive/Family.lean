import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Finite families of residual additive kernels

For annulus data with time power one and state power one, finitely many real
ordinary centers carry residual data with fixed radii and, for both signs,
an actual residual additive kernel on its admitted box with a library, whose
transfer is the end value of every solution of the residual additive
equation in the state disk and has nonzero input derivative; every realized
ordinary block lies within the parameter slack of a center.
Source: 10-terminal.tex:486-517; 06-additive.tex:11-15,410-430.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- A finite family of residual data and residual additive kernels covering
the realized ordinary blocks. -/
structure ResidualFamily (N : AnnulusData P ε) (ρ₁ ρ₃ M C : ℝ) (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃)
    (D : ℕ) (amp inRad pSlack : ℝ) where
  count : ℕ
  ω₀ : Fin count → Space N.factor.ordinaryCount
  Rd : ∀ q, AnnResidual N (ω₀ q) ρ₁ ρ₃ M C
  thr : Fin count → Bool → ℝ
  thr_large : ∀ q σ, 1 < thr q σ
  K : ∀ q σ, ScalarKernel (bDim (residualSpec (Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D))
  cert : ∀ q σ, AdditiveBCertificate (K q σ)
    (residualSpec (Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D)
  lib : ∀ q σ, RetestablePrimitiveLibrary (.additiveB _ (cert q σ))
  dom : ∀ q σ, (K q σ).domain = admitBox (N.profiles.count + 1) N.profiles.count
    N.profiles.count N.factor.ordinaryCount (thr q σ) amp inRad pSlack 0 (ω₀ q)
  uniq : ∀ q σ, ∀ x ∈ (K q σ).domain, ∀ y : ℝ → ℝ,
    y 0 = layState (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount x →
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y
      (addBFormula (residualSpec (Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D) x t (y t)) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, |y t - 0| < residStateR ρ₁ ρ₃) → (K q σ).transfer x = y 1
  deriv_ne : ∀ q σ, ∀ x ∈ (K q σ).domain,
    deriv (fun y => (K q σ).transfer
      (withStateB (residualSpec (Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D) x y))
      (layState (N.profiles.count + 1) N.profiles.count N.profiles.count
        N.factor.ordinaryCount x) ≠ 0
  room : ∀ q σ, UniformKernelStateRoom (K q σ)
  /-- Bounds on the same chosen kernels and independent domains, before word assembly.
  Source: 10-terminal.tex:950–981. -/
  working : ∀ q σ, (PrimitiveCertificate.additiveB _ (cert q σ)).WorkingRoom
  cover : ∀ x ∈ P.region, ∃ q,
    ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) - ω₀ q‖ < pSlack

end Hilbert16.PowerAnnuli
