import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.Candidate
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningRootExpansion
import Hilbert16.Blueprint.PacketTests

/-!
# `OwningApproximationControl`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningApproximation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Numerical controls on the actual candidate and its actual composite
residual. All requested residual derivatives are inputs, obtained from
finite Taylor cancellation and differentiated remainder bounds.
No derivative of the numerical error function is assumed.
Source: 04-calculus.tex:1050–1073. -/
structure OwningApproximationControl {p q N N' : ℕ} {P Q : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} {U : ComplexTubeTrial Q N'}
    {B : ComplexTubeRoot T} {D : ComplexTubeRoot U} (A : OwningRootExpansion B D)
    (r : ℕ) (K : ℝ) (error : ComplexSpace p → ℝ) : Prop where
  same_source : P.sourceDomain = Q.sourceDomain
  /-- All finite derivatives of the actual owning approximation.
  Source: 04-calculus.tex:101–109,1012–1048. -/
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) A.candidate P.sourceDomain
  room : ∀ y ∈ P.sourceDomain, (y, A.candidate y) ∈ P.tube
  candidate_bound : ∀ word : List (ComplexDerivativeSlot p),
    0 < word.length → word.length ≤ r + 1 → ∀ y ∈ P.sourceDomain,
      ‖complexVectorJet word A.candidate y‖ ≤ K
  error_nonnegative : ∀ y ∈ P.sourceDomain, 0 ≤ error y
  residual : ∀ word : List (ComplexDerivativeSlot p), word.length ≤ r →
    ∀ y ∈ P.sourceDomain,
      ‖complexVectorJet word (fun z => P.equation (z, A.candidate z)) y‖ ≤ error y
