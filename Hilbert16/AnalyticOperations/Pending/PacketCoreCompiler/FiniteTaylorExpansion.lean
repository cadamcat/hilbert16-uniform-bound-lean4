import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
/-! # Finite Taylor expansion of actual weighted child sums -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint
open scoped BigOperators

variable {s : ℕ}

/-- Each Taylor slot retains its input color and a child from that input's
own finite set. Repeated children occupy separate ordered slots. -/
abbrev FiniteTaylorIndex (children : Fin s → Finset ℝ) (N : ℕ) :=
  Σ p : Fin N, Σ color : Fin p.val → Fin s, (q : Fin p.val) → ↥(children (color q))

/-- The total owning exponent of one actual colored child word. -/
def finiteTaylorExponent {children : Fin s → Finset ℝ} {N : ℕ}
    (u : FiniteTaylorIndex children N) : ℝ :=
  ∑ q, (u.2.2 q).val

/-- The exact normalized coefficient of an ordered colored child word,
before its extracted owning exponential is applied. -/
def finiteTaylorCoefficient {children : Fin s → Finset ℝ} {N : ℕ}
    (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (value : Fin s → ℝ → ℂ)
    (u : FiniteTaylorIndex children N) : ℂ :=
  (1 / (u.1.val.factorial : ℂ)) * analyticCoordinateJet (List.ofFn u.2.1) f y *
    ∏ q, value (u.2.1 q) (u.2.2 q).val

/-- A product of original extracted child weights has precisely the
exponential of their total exponent, including the empty product. -/
theorem prod_child_weights {p : ℕ} (a : Fin p → ℝ) (Z : ℂ) :
    (∏ q, Complex.exp (-(a q : ℂ) * Z)) =
      Complex.exp (-((∑ q, a q : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_sum]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Complex.ofReal_sum]

/-- Finite distributivity expands the actual colored Taylor polynomial
without merging children from different input supports. -/
theorem polynomial_weighted_children (children : Fin s → Finset ℝ) (N : ℕ)
    (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (value : Fin s → ℝ → ℂ) (Z : ℂ) :
    polynomial N f y (fun i => ∑ a : ↥(children i),
      Complex.exp (-(a.val : ℂ) * Z) * value i a.val) =
      ∑ u : FiniteTaylorIndex children N,
        Complex.exp (-(finiteTaylorExponent u : ℂ) * Z) * finiteTaylorCoefficient f y value u := by
  classical
  unfold polynomial
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro color _
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, prod_child_weights]
  dsimp [finiteTaylorExponent, finiteTaylorCoefficient]
  ring

end Hilbert16.AnalyticOperations.ArgumentTaylor
