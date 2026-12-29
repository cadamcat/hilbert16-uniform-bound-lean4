import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Mathlib.Algebra.MvPolynomial.Variables
import Hilbert16.Blueprint.FlagCalculus.ImplicitPolynomialRefinement
/-!
# Original raw coefficient germs on finite common rooms

Two finite coefficient rooms using the same lifted old determination
represent the same original raw functions on their overlap. Their unknown
derivatives are compared before either root graph is substituted.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- All finite unknown Wirtinger derivatives depend only on the actual
local germ. This is equality of derivatives of functions, rather than
differentiation of numerical asymptotic estimates. -/
theorem unknownWirtingerJet_eventuallyEq {q : ℕ} {f g : ComplexSpace q → ℂ}
    {x : ComplexSpace q} (h : f =ᶠ[𝓝 x] g) (word : List (Fin q)) :
    unknownWirtingerJet word f =ᶠ[𝓝 x] unknownWirtingerJet word g := by
  induction word with
  | nil => exact h
  | cons i word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [unknownWirtingerJet, hy]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m}

namespace FiniteOwningCoefficientField

variable (C D : FiniteOwningCoefficientField P sign band)

end FiniteOwningCoefficientField

end Hilbert16.Blueprint
