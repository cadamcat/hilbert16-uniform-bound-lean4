import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `FiniteOwningCoefficientField`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Actual old child functions on one finite common outer tube. The
selected terms are positive owning exponents. The zero child is the actual
outer equation, and its limiting linearization is complex linear.

Only this finite child list shares a tube; further coefficient requests
may shrink the room. The complex roots and their original real-linear
regularity have already been constructed.
Source: 04-calculus.tex:1006–1031. -/
structure FiniteOwningCoefficientField (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) where
  terms : Finset ℝ
  positive : ∀ a ∈ terms, 0 < a
  outer : ComplexTubeEquation (n + k) q
  tube_source : ∀ z ∈ outer.tube, z.1 ∈ outer.sourceDomain
  order : ℕ
  trial : ComplexTubeTrial outer order
  outerRoot : ComplexTubeRoot trial
  limitingJacobian : ComplexSpace q ≃L[ℂ] ComplexSpace q
  actual_linearization : outer.linearization = limitingJacobian.restrictScalars ℝ
  coefficient : ℝ → (ComplexSpace (n + k) × ComplexSpace q) → ComplexSpace q
  /-- Smooth original coefficient functions before outer-root substitution.
  Source: 04-calculus.tex:101–109,1033–1048,1080–1087. -/
  smooth : ∀ a ∈ insert 0 terms, ContDiffOn ℝ (⊤ : ℕ∞) (coefficient a) outer.tube
  absent : ∀ a, a ∉ insert 0 terms → coefficient a = 0
  zero_child : Set.EqOn (coefficient 0) outer.equation outer.tube
  lift : Tag
  actual : ∀ a ∈ insert 0 terms, ∀ y x, (y, x) ∈ outer.tube → ∀ i,
    ∃ r : RepresentativeAt ((P.equation i).raw sign (PacketLabel.child band 0 a)) lift
      (ordinaryGraphInput y x), coefficient a (y, x) i = r.value
