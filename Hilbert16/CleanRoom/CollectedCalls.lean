import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedOrder
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
/-! # The analytic evaluations after distributing products

Distribution can repeat an evaluation, but every call still
comes from one of the original operands. Expanding a named
monomial changes only the argument expressions of that call.
Source: `05-elimination.tex:264–281,310–317,408–423,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {f : PacketFormula d n m k}
  {c : AnalyticCall d n m k} {t : ProductTerm d n m k}

private theorem product_calls (xs : List (PacketFormula d n m k)) :
    (xs.foldr PacketFormula.mul (.const 1)).calls = xs.flatMap PacketFormula.calls := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, calls, ih, List.flatMap_cons]

private theorem sum_calls (ts : List (ProductTerm d n m k)) :
    ((ts.map productFormula).foldr PacketFormula.add (.const 0)).calls =
      ts.flatMap (fun x => x.2.flatMap PacketFormula.calls) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.foldr_cons, calls, ih, List.flatMap_cons,
      productFormula, calls, calls, List.nil_append, product_calls]

private theorem from_term (term : t ∈ f.products) (call : c ∈ t.2.flatMap PacketFormula.calls) :
    c ∈ f.calls := by
  induction f generalizing t with
  | add v w left right =>
    rw [calls]
    exact List.mem_append.mpr ((List.mem_append.mp term).imp (fun h => left h call)
      (fun h => right h call))
  | mul v w left right =>
    obtain ⟨p, hp, found⟩ := List.mem_flatMap.mp term
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp found
    rw [joinTerm, List.flatMap_append] at call
    rw [calls]
    exact List.mem_append.mpr ((List.mem_append.mp call).imp (left hp) (right hq))
  | monomial =>
    obtain rfl := List.mem_singleton.mp term
    cases call
  | _ =>
    obtain rfl := List.mem_singleton.mp term
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using call

theorem mem_calls_collected : c ∈ f.collected.calls ↔ c ∈ f.calls := by
  refine ⟨fun h => ?_, fun h => f.calls_collected.subset h⟩
  rw [collected, sum_calls] at h
  obtain ⟨t, term, call⟩ := List.mem_flatMap.mp h
  exact from_term term call

theorem mem_calls_distributed (known : ℕ → Option (Space m)) :
    c ∈ (f.expose known).collected.calls ↔ ∃ z ∈ f.calls, z.expose known = c := by
  rw [mem_calls_collected, calls_expose, List.mem_map]

#print axioms mem_calls_collected
#print axioms mem_calls_distributed

end Hilbert16.CleanRoom.PacketFormula
