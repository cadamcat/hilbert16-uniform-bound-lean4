import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Exact collection of exponential factors before inversion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

abbrev ProductTerm (d n m k : ℕ) := Space m × List (PacketFormula d n m k)

def joinTerm (a b : ProductTerm d n m k) : ProductTerm d n m k :=
  (a.1 + b.1, a.2 ++ b.2)

/-- Distribute the arithmetic and combine all monomials of each
product. Keep ordinary functions, stored slots and jets intact.
In particular an exponential growing on its own need not leave
a divisor in a product of positive order.
Source: `05-elimination.tex:178–182,264–269,283–293,452–461`. -/
def products : PacketFormula d n m k → List (ProductTerm d n m k)
  | .monomial γ => [(γ,[])]
  | .add f g => f.products ++ g.products
  | .mul f g => f.products.flatMap fun a => g.products.map (joinTerm a)
  | f => [(0,[f])]

/-- At each boundary of an independent jet or analytic argument
repeat the collection in that expression's own arithmetic.
Source: `05-elimination.tex:264–269,305–316,452–461`. -/
def innerExponents : PacketFormula d n m k → List (Space m)
  | .base _ | .ordinary _ | .monomial _ | .const _ => []
  | .add f g | .mul f g => f.innerExponents ++ g.innerExponents
  | .deriv _ f | .freeDeriv _ f => f.products.map Prod.fst ++ f.innerExponents
  | .analytic _ _ _ fs =>
      (List.ofFn fun i => (fs i).products.map Prod.fst ++ (fs i).innerExponents).flatten

def exponents (f : PacketFormula d n m k) : List (Space m) :=
  f.products.map Prod.fst ++ f.innerExponents

variable (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
  (x : Space (n + k))

def termValue (a : ProductTerm d n m k) : ℝ :=
  Real.exp (-(∑ i, a.1 i * scale x i)) * (a.2.map fun f => f.eval base scale x).prod

theorem termValue_joinTerm (a b : ProductTerm d n m k) :
    termValue base scale x (joinTerm a b) =
      termValue base scale x a * termValue base scale x b := by
  simp only [termValue,joinTerm,Pi.add_apply,add_mul,Finset.sum_add_distrib,
    neg_add,Real.exp_add,List.map_append,List.prod_append]
  ring

theorem termValue_products_mul (as bs : List (ProductTerm d n m k)) :
    ((as.flatMap fun a => bs.map (joinTerm a)).map (termValue base scale x)).sum =
      (as.map (termValue base scale x)).sum * (bs.map (termValue base scale x)).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons,add_mul]
    congr 1
    clear ih
    induction bs with
    | nil => simp
    | cons b bs ih' =>
      simp only [List.map_cons,List.sum_cons,termValue_joinTerm,mul_add]
      exact congrArg (_ + ·) ih'

/-- The collection leaves the actual value at every independent
input unchanged, even for signed or vanishing summands.
Source: `05-elimination.tex:283–287`. -/
theorem products_eval (f : PacketFormula d n m k) :
    (f.products.map (termValue base scale x)).sum = f.eval base scale x := by
  induction f with
  | add f g hf hg => rw [products,List.map_append,List.sum_append,hf,hg,eval]
  | mul f g hf hg => rw [products,termValue_products_mul,hf,hg,eval]
  | monomial γ => simp [products,termValue,eval]
  | _ => simp [products,termValue]

#print axioms products_eval

end Hilbert16.CleanRoom.PacketFormula
