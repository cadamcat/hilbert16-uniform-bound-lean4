import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData

/-!
# `contDiffOn_owningPolynomial`

One declaration of `Hilbert16.Blueprint.FlagCalculus.AmbientUnits`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {C : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C}

namespace Packages

end Packages

/-- A polynomial of actual smooth factors remains smooth on their common
room. The expression is evaluated before any graph restriction. -/
theorem contDiffOn_owningPolynomial {p q : ℕ} (D : Set (ComplexSpace p × ComplexSpace q))
    (v : OwningTaylorAtom q → (ComplexSpace p × ComplexSpace q) → ℂ)
    (hv : ∀ atom, ContDiffOn ℝ (⊤ : ℕ∞) (v atom) D) (f : OwningCoefficientPolynomial q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => MvPolynomial.eval (fun atom => v atom z) f) D := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => a) D)
  | add f g hf hg => simpa only [map_add, Pi.add_apply] using hf.add hg
  | mul_X f atom hf => simpa only [map_mul, MvPolynomial.eval_X] using hf.mul (hv atom)
