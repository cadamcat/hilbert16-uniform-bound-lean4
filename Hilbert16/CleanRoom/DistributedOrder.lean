import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
/-! # Order of the original factors after distribution

In a product of two sums take the left factors once from
each row of the expansion. In the last row also take each
of the right factors. This retains the full original order,
including repeated analytic calls.
Source: `05-elimination.tex:264–281,283–293,310–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

def productFactors (t : ProductTerm d n m k) := t.2.flatMap factorsInOrder

theorem productFactors_join (a b : ProductTerm d n m k) :
    productFactors (joinTerm a b) = productFactors a ++ productFactors b := by
  simp [productFactors, joinTerm]

theorem right_factors_sublist (a : ProductTerm d n m k) (bs : List (ProductTerm d n m k)) :
    (bs.flatMap productFactors).Sublist ((bs.map (joinTerm a)).flatMap productFactors) := by
  induction bs with
  | nil => exact .refl _
  | cons b bs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, productFactors_join]
    exact (List.sublist_append_right _ _).append ih

theorem row_factors_sublist (a : ProductTerm d n m k) (bs : List (ProductTerm d n m k))
    (exist : ∃ t, t ∈ bs) :
    (productFactors a ++ bs.flatMap productFactors).Sublist
      ((bs.map (joinTerm a)).flatMap productFactors) := by
  cases bs with
  | nil => simp at exist
  | cons b bs =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, productFactors_join,
      ← List.append_assoc]
    exact (List.Sublist.refl _).append (right_factors_sublist a bs)

theorem distributed_factors (as bs : List (ProductTerm d n m k))
    (left : ∃ t, t ∈ as) (right : ∃ t, t ∈ bs) :
    (as.flatMap productFactors ++ bs.flatMap productFactors).Sublist
      ((as.flatMap fun a => bs.map (joinTerm a)).flatMap productFactors) := by
  induction as with
  | nil => simp at left
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append]
    have row := row_factors_sublist a bs right
    cases as with
    | nil =>
      simp only [List.flatMap_nil, List.append_nil]
      exact row
    | cons t ts =>
      rw [List.append_assoc]
      exact ((List.sublist_append_left _ _).trans row).append (ih ⟨t, List.mem_cons_self⟩)

theorem factors_products_sublist (f : PacketFormula d n m k) :
    f.factorsInOrder.Sublist (f.products.flatMap productFactors) := by
  induction f with
  | add f g hf hg =>
    rw [factorsInOrder, products, List.flatMap_append]
    exact hf.append hg
  | mul f g hf hg =>
    rw [factorsInOrder, products]
    exact (hf.append hg).trans (distributed_factors _ _ f.products_exist g.products_exist)
  | _ => simp [factorsInOrder, products, productFactors]

#print axioms distributed_factors
#print axioms factors_products_sublist

end Hilbert16.CleanRoom.PacketFormula
