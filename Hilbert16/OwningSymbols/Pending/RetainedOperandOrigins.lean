import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
/-! # Origins of the retained derivative operand items

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private derivTailTransitions_prefix derivSymbolTransitions_prefix
  from Hilbert16.OwningSymbols.Pending.DerivRequests

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  {p q : Fin m} {π : Space p.val} {R : PacketRequest m n k b}

/-- The derivative sends explicit occurrences to the same owner and region.
Every use made by a source transition is at or after the tail's root. -/
theorem derivTailRequest_earlierUsesFrom (slot : ComplexDerivativeSlot (n + k))
    (hR : PrefixTailRequest p π R) : EarlierUsesFrom p R (derivTailRequest V S p π slot R) := by
  intro u used early
  simp only [derivTailRequest, List.mem_append] at used
  rcases used with ((original | fiber) | fromTransition) | derivativeChildren
  · exact ⟨u, original, rfl, rfl⟩
  · obtain ⟨v, original, mapped⟩ := List.mem_flatMap.mp fiber
    cases main : v.backgroundNode with
    | none =>
      simp only [main, List.mem_map] at mapped
      obtain ⟨_, _, rfl⟩ := mapped
      exact ⟨v, original, rfl, rfl⟩
    | some node =>
      simp only [main] at mapped
      exact (List.not_mem_nil mapped).elim
  · obtain ⟨t, original, member⟩ := List.mem_flatMap.mp fromTransition
    obtain ⟨s, transition, child⟩ := List.mem_flatMap.mp member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    exact (not_lt_of_ge (derivTailTransitions_prefix V S p π hR original transition).1 early).elim
  · obtain ⟨t, original, child⟩ := List.mem_flatMap.mp derivativeChildren
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    exact (not_lt_of_ge (Fin.le_iff_val_le_val.mpr (hR.2 t original).1) early).elim

/-- Derivative uses of a later symbol either copy an actual input occurrence
or live on a transition of that symbol, at or after its owning band. -/
theorem derivSymbolRequest_earlierUsesFrom (ordered : p ≤ q) :
    EarlierUsesFrom p R (derivSymbolRequest V S p π q R) := by
  intro u used early
  rcases List.mem_append.mp used with fiber | fromTransition
  · obtain ⟨v, original, mapped⟩ := List.mem_flatMap.mp fiber
    cases main : v.backgroundNode with
    | none =>
      simp only [main, List.mem_map] at mapped
      obtain ⟨_, _, rfl⟩ := mapped
      exact ⟨v, original, rfl, rfl⟩
    | some node =>
      simp only [main] at mapped
      exact (List.not_mem_nil mapped).elim
  · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp fromTransition
    obtain ⟨s, transition, child⟩ := List.mem_flatMap.mp member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
    exact (not_lt_of_ge (ordered.trans (derivSymbolTransitions_prefix V S p π q t transition).1) early).elim

/-- A terminal label of the operand tail is either given or has the depth
of a listed output coefficient. Terminal children are fringe occurrences. -/
theorem derivTailRequest_terminalLabelsFrom (slot : ComplexDerivativeSlot (n + k)) :
    TerminalLabelsFrom R (derivTailRequest V S p π slot R) := by
  classical
  intro ⟨x, used, terminal⟩
  simp only [derivTailRequest, Finset.mem_union, List.mem_toFinset] at used
  rcases used with (original | fiber) | fromTransition
  · exact ⟨x, original, terminal⟩
  · obtain ⟨y, listed, member⟩ := List.mem_flatMap.mp fiber
    obtain ⟨l, _, member⟩ := List.mem_flatMap.mp member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact ⟨y, Finset.mem_toList.mp listed, terminal⟩
  · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp fromTransition
    obtain ⟨s, _, selected⟩ := List.mem_flatMap.mp member
    obtain rfl := List.mem_singleton.mp selected
    exact (s.band.isLt.ne terminal).elim

/-- The later symbol inherits the depth of a listed output when its
prepared operand carries a terminal label. -/
theorem derivSymbolRequest_terminalLabelsFrom : TerminalLabelsFrom R (derivSymbolRequest V S p π q R) := by
  classical
  intro ⟨x, used, terminal⟩
  rcases Finset.mem_union.mp used with fiber | fromTransition
  · obtain ⟨y, listed, member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fiber)
    unfold derivSymbolFiberLabels at member
    split at member
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
      exact ⟨y, Finset.mem_toList.mp listed, terminal⟩
    · exact (List.not_mem_nil member).elim
  · obtain ⟨t, _, member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fromTransition)
    obtain ⟨s, _, selected⟩ := List.mem_flatMap.mp member
    obtain rfl := List.mem_singleton.mp selected
    exact (s.band.isLt.ne terminal).elim

#print axioms derivTailRequest_earlierUsesFrom
#print axioms derivSymbolRequest_earlierUsesFrom
#print axioms derivTailRequest_terminalLabelsFrom
#print axioms derivSymbolRequest_terminalLabelsFrom

end Hilbert16.OwningSymbols
