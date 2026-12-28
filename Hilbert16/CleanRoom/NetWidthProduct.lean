import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
/-! # The whole numerator of a width multiplier

If the outer exponent of a unit becomes nonnegative after
multiplication by the width, take the reverse Taylor polynomial
of that whole numerator. The inverse needed in the product is
then just the inverse of the width monomial. The same collection
works with any earlier pure monomial slots exposed.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} (j : Fin d) (G : PacketFormula d n m k) (ν μ : Space m)

def numeratorUnit (j : Fin d) (G : PacketFormula d n m k) (ν : Space m) :=
  ((PacketFormula.base j).mul (.monomial (-ν))).mul G

theorem numerator_value (base : Fin d → Space (n + k) → ℝ)
    (scale : Space (n + k) → Space m) (x : Space (n + k)) :
    ((numeratorUnit j G ν).mul (.monomial (ν + μ))).eval base scale x =
      base j x * (G.mul (.monomial μ)).eval base scale x := by
  simp only [numeratorUnit, eval, Pi.neg_apply, Pi.add_apply, neg_mul, add_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_neg, neg_add, Real.exp_add]
  rw [Real.exp_neg (∑ i, ν i * scale x i)]
  field_simp

private theorem product_exponents (v : PacketFormula d n m k) :
    ((((v.mul (.monomial (-ν))).mul G).mul (.monomial (ν + μ))).products.map Prod.fst) =
      (v.mul (G.mul (.monomial μ))).products.map Prod.fst := by
  simp only [products, List.map_flatMap, List.flatMap_assoc, List.flatMap_map,
    List.map_singleton, List.flatMap_singleton]
  apply congrArg (fun f => v.products.flatMap f)
  funext t
  apply congrArg (fun f => G.products.flatMap f)
  funext r
  apply congrArg (fun z : Space m => [z])
  change t.1 + -ν + r.1 + (ν + μ) = t.1 + (r.1 + μ)
  abel

theorem numerator_exponents (known : ℕ → Option (Space m)) :
    ((((numeratorUnit j G ν).mul (.monomial (ν + μ))).expose known).exponents) =
      (((PacketFormula.base j).mul (G.mul (.monomial μ))).expose known).exponents := by
  let v : PacketFormula d n m k := (PacketFormula.base j).expose known
  change (((v.mul (.monomial (-ν))).mul (G.expose known)).mul (.monomial (ν + μ))).exponents =
    (v.mul ((G.expose known).mul (.monomial μ))).exponents
  simp only [exponents, product_exponents, innerExponents, List.append_nil]

#print axioms numerator_value
#print axioms numerator_exponents

end Hilbert16.CleanRoom.PacketFormula
