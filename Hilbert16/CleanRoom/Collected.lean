import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
/-! # Reconstructing the collected arithmetic of a packet formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

def productFormula (a : ProductTerm d n m k) : PacketFormula d n m k :=
  .mul (.monomial a.1) (a.2.foldr .mul (.const 1))

def collected (f : PacketFormula d n m k) : PacketFormula d n m k :=
  (f.products.map productFormula).foldr .add (.const 0)

/-- Only arithmetic containing several literal exponential factors
uses the collection rule. Atomic uses keep their positions.
Source: `05-elimination.tex:264–269,283–293`. -/
def factorCount : PacketFormula d n m k → ℕ
  | .monomial _ => 1
  | .add f g | .mul f g => f.factorCount + g.factorCount
  | _ => 0

variable (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
  (x : Space (n + k))

theorem eval_productFormula (a : ProductTerm d n m k) :
    (productFormula a).eval base scale x = termValue base scale x a := by
  have prod (l : List (PacketFormula d n m k)) :
      (l.foldr PacketFormula.mul (.const 1)).eval base scale x =
        (l.map fun f => f.eval base scale x).prod := by
    induction l with
    | nil => simp [eval]
    | cons h t ih => simp only [List.foldr_cons,eval,ih,List.map_cons,List.prod_cons]
  simp only [productFormula,eval,prod,termValue]

theorem eval_collected (f : PacketFormula d n m k) :
    f.collected.eval base scale x = f.eval base scale x := by
  rw [← products_eval base scale x f, collected]
  generalize f.products = terms
  induction terms with
  | nil => simp [eval]
  | cons h t ih =>
    simp only [List.map_cons,List.foldr_cons,eval,ih,eval_productFormula,List.sum_cons]

#print axioms eval_collected

end Hilbert16.CleanRoom.PacketFormula
