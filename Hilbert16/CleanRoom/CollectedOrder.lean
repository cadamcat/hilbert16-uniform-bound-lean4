import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.DistributedOrder
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ScalarReads
/-! # The old calls and slot reads in the collected expression

The distributed arithmetic retains the old calls as a sublist,
even when some of them occur several more times in the new
expression. No original slot read is lost in distribution.
Source: `05-elimination.tex:264–281,283–293,310–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

theorem factors_collected_terms (terms : List (ProductTerm d n m k)) :
    (terms.flatMap productFactors).Sublist
      ((terms.map productFormula).foldr PacketFormula.add (.const 0)).factorsInOrder := by
  induction terms with
  | nil => exact List.nil_sublist _
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_cons, List.foldr_cons, factorsInOrder, productFormula,
      factorsInOrder, factorsInOrder, List.nil_append, factors_fold_product]
    exact (List.sublist_append_left _ _).append ih

theorem factors_collected (f : PacketFormula d n m k) :
    f.factorsInOrder.Sublist f.collected.factorsInOrder :=
  f.factors_products_sublist.trans (factors_collected_terms f.products)

theorem calls_collected (f : PacketFormula d n m k) : f.calls.Sublist f.collected.calls := by
  rw [← factors_calls, ← f.collected.factors_calls]
  exact f.factors_collected.flatMap PacketFormula.calls

theorem reads_collected (f : PacketFormula d n m k) (j : ℕ) (read : f.readsSlot j) :
    f.collected.readsSlot j := by
  obtain ⟨z, mem, use⟩ := (f.factors_reads j).mp read
  exact (f.collected.factors_reads j).mpr ⟨z, f.factors_collected.subset mem, use⟩

#print axioms factors_collected
#print axioms calls_collected
#print axioms reads_collected

end Hilbert16.CleanRoom.PacketFormula
