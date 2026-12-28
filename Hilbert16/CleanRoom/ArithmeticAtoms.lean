import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.StoredFactors
/-! # The factors retained during exact collection

Collect the literal exponentials in a product. The remaining
factors keep their original order within each term. Independent
derivatives and analytic arguments begin their own arithmetic.
Source: `05-elimination.tex:264–281,283–293,310–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

def factorsInOrder : PacketFormula d n m k → List (PacketFormula d n m k)
  | .monomial _ => []
  | .add f g | .mul f g => f.factorsInOrder ++ g.factorsInOrder
  | f => [f]

theorem factors_calls (f : PacketFormula d n m k) :
    f.factorsInOrder.flatMap PacketFormula.calls = f.calls := by
  induction f with
  | add f g hf hg | mul f g hf hg =>
    simp only [factorsInOrder, List.flatMap_append, hf, hg, calls]
  | _ => simp [factorsInOrder, calls]

theorem factors_reads (f : PacketFormula d n m k) (j : ℕ) :
    f.readsSlot j ↔ ∃ z ∈ f.factorsInOrder, z.readsSlot j := by
  induction f with
  | add f g hf hg | mul f g hf hg =>
    simp only [factorsInOrder, readsSlot, List.mem_append, hf, hg]
    grind
  | _ => simp [factorsInOrder, readsSlot]

theorem reads_expose (f : PacketFormula d n m k) (known : ℕ → Option (Space m))
    (j : ℕ) (unknown : known j = none) (read : f.readsSlot j) : (f.expose known).readsSlot j := by
  induction f with
  | base i =>
    obtain rfl : i.val = j := read
    rw [expose, unknown]
    exact rfl
  | ordinary | const | monomial => cases read
  | add f g hf hg | mul f g hf hg => exact Or.imp hf hg read
  | deriv i f hf | freeDeriv i f hf => exact hf read
  | analytic s G O fs ih =>
    obtain ⟨i, hi⟩ := read
    exact ⟨i, ih i hi⟩

theorem products_exist (f : PacketFormula d n m k) : ∃ t, t ∈ f.products := by
  induction f with
  | add f g hf _ =>
    obtain ⟨t, ht⟩ := hf
    exact ⟨t, List.mem_append_left _ ht⟩
  | mul f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨joinTerm a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩
  | _ => exact ⟨_, List.mem_cons_self⟩

theorem factors_fold_product (xs : List (PacketFormula d n m k)) :
    (xs.foldr PacketFormula.mul (.const 1)).factorsInOrder =
      xs.flatMap factorsInOrder ++ [.const 1] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, factorsInOrder, ih, List.flatMap_cons, List.append_assoc]

#print axioms factors_calls
#print axioms factors_reads
#print axioms reads_expose
#print axioms products_exist

end Hilbert16.CleanRoom.PacketFormula
