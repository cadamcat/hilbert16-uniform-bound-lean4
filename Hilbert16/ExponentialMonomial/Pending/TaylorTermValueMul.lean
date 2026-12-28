import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-!
# Algebra of Taylor values
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- Values of terms are multiplicative.
Sketch: unfold `TaylorTerm.value` and `TaylorTerm.mul`; the coefficients
multiply, `List.map_append` and `List.prod_append` split the factor product,
`Pi.add_apply`, `Nat.cast_add`, `add_mul`, `Finset.sum_add_distrib` and
`Complex.exp_add` split both exponentials (the second after `neg_add`);
finish with `ring`. -/
theorem TaylorTerm.value_mul (v : TermValuation m d) (τ σ : TaylorTerm m d) :
    (τ.mul σ).value v = τ.value v * σ.value v := by
  unfold TaylorTerm.value TaylorTerm.mul
  simp only [List.map_append, List.prod_append, Pi.add_apply, Nat.cast_add, add_mul,
    Finset.sum_add_distrib, Complex.ofReal_add, neg_add, Complex.exp_add]
  ring

end Hilbert16.ExponentialMonomial
