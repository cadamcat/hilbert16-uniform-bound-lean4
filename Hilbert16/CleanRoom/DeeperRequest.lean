import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TrimTransition
/-! # Prior finite demands for the input precision -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Set

variable {m n k : ℕ} {b : Space n} {R R' : PacketRequest m n k b}

open Classical in
/-- At each zero prefix ensure a unit of depth beyond the
nonnegative part of the output budget.
Source: `04-calculus.tex:95–109,288–313,494–537,632–652`. -/
def deeperRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  {R with transitions := R.transitions ++
    (R.transitions.filter fun u => decide (u.prefixValues = 0)).map deeperInput}

theorem deeperRequest_mem {u : TransitionRequest m} :
    u ∈ (deeperRequest R).transitions ↔ u ∈ R.transitions ∨
      ∃ v ∈ R.transitions, v.prefixValues = 0 ∧ deeperInput v = u := by
  classical
  simp only [deeperRequest,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem deeperRequest_base (R : PacketRequest m n k b) : R.Refines (deeperRequest R) :=
  ⟨Subset.rfl,Subset.rfl,Subset.rfl,fun _ h => h,le_rfl,fun _ => le_rfl,
    fun _ h => deeperRequest_mem.mpr (.inl h),Subset.rfl,le_rfl,le_rfl,le_rfl,Subset.rfl,
    Subset.rfl,fun _ h => h⟩

theorem deeperRequest_refines (ref : R.Refines R') :
    (deeperRequest R).Refines (deeperRequest R') := by
  obtain ⟨labels,joins,words,uses,weight,eps,items,rest⟩ := ref
  refine ⟨labels,joins,words,uses,weight,eps,?_,rest⟩
  intro u hu
  rw [deeperRequest_mem] at hu ⊢
  rcases hu with h | ⟨v,h,zero,rfl⟩
  · exact .inl (items u h)
  · exact .inr ⟨v,items v h,zero,rfl⟩

/-- At an earlier join no new budget is introduced by this
operation on the two requests. Source: `03-separation.tex:91–112,132–147`. -/
theorem deeperRequest_later (later : LaterRequestExtension R R') :
    LaterRequestExtension (deeperRequest R) (deeperRequest R') := by
  obtain ⟨ref,eps,powers,len,collar,normal,held⟩ := later
  refine ⟨deeperRequest_refines ref,eps,powers,len,collar,normal,?_⟩
  intro u hu side
  rw [deeperRequest_mem] at hu ⊢
  rcases hu with h | ⟨v,h,zero,rfl⟩
  · exact .inl (held u h side)
  · exact .inr ⟨v,held v h side,zero,rfl⟩

#print axioms deeperRequest_mem
#print axioms deeperRequest_base
#print axioms deeperRequest_later

end Hilbert16.CleanRoom.Calculation
