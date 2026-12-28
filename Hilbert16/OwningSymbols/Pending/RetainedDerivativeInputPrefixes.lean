import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
/-! # The common prefixes of the retained derivative's input requests

Source: 04-calculus.tex:101–127,245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private derivTailTransitions_prefix derivSymbolTransitions_prefix
  from Hilbert16.OwningSymbols.Pending.DerivRequests

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem underPrefix_of_restrict {j p : Fin m} {μ : Space j.val}
    {π : Space p.val} {α : PacketLabel m}
    (root : UnderPrefix j μ (⟨p.castSucc, π⟩ : PacketLabel m))
    (inside : UnderPrefix p π α) : UnderPrefix j μ α := by
  obtain ⟨early, matchesRoot⟩ := root
  obtain ⟨depth, matchesChild⟩ := inside
  refine ⟨early.trans depth, fun x => ?_⟩
  exact (matchesChild (Fin.castLE early x)).trans (matchesRoot x)

/-- The derivative's tail input keeps every common prefix of the original
tail and its requested items. -/
theorem derivTailRequest_underPrefix (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) {j p : Fin m} {π : Space p.val} {μ : Space j.val}
    (slot : ComplexDerivativeSlot (n + k)) {R : PacketRequest m n k b}
    (hR : PrefixTailRequest p π R) (input : RequestUnderPrefix j μ R)
    (root : UnderPrefix j μ (⟨p.castSucc, π⟩ : PacketLabel m)) :
    RequestUnderPrefix j μ (derivTailRequest V S p π slot R) := by
  classical
  have mapped {x l : Bool × PacketLabel m} (asked : l ∈ derivTailFiberLabels V S p π x) :
      UnderPrefix j μ l.2 := by
    obtain ⟨q, _, mapped⟩ := List.mem_flatMap.mp asked
    obtain ⟨pr, selected, rfl⟩ := List.mem_map.mp mapped
    exact underPrefix_of_restrict root (of_decide_eq_true (List.mem_filter.mp selected).2)
  have transition {t s : TransitionRequest m} (asked : t ∈ R.transitions)
      (selected : s ∈ derivTailTransitions V S p π t) :
      UnderPrefix j μ (⟨s.band.castSucc, s.prefixValues⟩ : PacketLabel m) := by
    obtain ⟨depth, coords⟩ := derivTailTransitions_prefix V S p π hR asked selected
    have le := Fin.le_iff_val_le_val.mp depth
    exact underPrefix_of_restrict root ⟨le, fun x =>
      coords (Fin.castLE le x) x.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l asked
    simp only [derivTailRequest, Finset.mem_union, List.mem_toFinset] at asked
    rcases asked with (original | fiber) | fromTransition
    · exact input.labels l original
    · obtain ⟨_, _, inFiber⟩ := List.mem_flatMap.mp fiber
      exact mapped inFiber
    · obtain ⟨t, ht, label⟩ := List.mem_flatMap.mp fromTransition
      obtain ⟨_, selected, parent⟩ := List.mem_flatMap.mp label
      obtain rfl := List.mem_singleton.mp parent
      exact transition ht selected
  · intro u used
    simp only [derivTailRequest, List.mem_append] at used
    rcases used with ((original | fiber) | fromTransition) | derivativeChildren
    · exact input.uses u original
    · obtain ⟨v, _, mappedUse⟩ := List.mem_flatMap.mp fiber
      cases main : v.backgroundNode with
      | none =>
        simp only [main, List.mem_map] at mappedUse
        obtain ⟨_, selected, rfl⟩ := mappedUse
        exact mapped selected
      | some node =>
        simp only [main] at mappedUse
        exact (List.not_mem_nil mappedUse).elim
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp fromTransition
      obtain ⟨_, selected, child⟩ := List.mem_flatMap.mp child
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      exact underPrefix_child (transition ht selected) a
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp derivativeChildren
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      exact underPrefix_child (input.transitions t ht) a
  · intro t asked
    obtain ⟨_, original, selected⟩ := List.mem_flatMap.mp asked
    exact transition original selected

/-- The owning-symbol input of a derivative reads only below the symbol's
zero prefix. -/
theorem derivSymbolRequest_underZeroPrefix (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    {j q : Fin m} (earlier : j ≤ q) (R : PacketRequest m n k b) :
    RequestUnderPrefix j 0 (derivSymbolRequest V S p π q R) := by
  classical
  have root : UnderPrefix j 0 (⟨q.castSucc, 0⟩ : PacketLabel m) :=
    ⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩
  have mapped {x l : Bool × PacketLabel m} (asked : l ∈ derivSymbolFiberLabels V S p π q x) :
      UnderPrefix j 0 l.2 := by
    unfold derivSymbolFiberLabels at asked
    split at asked
    · obtain ⟨pr, selected, rfl⟩ := List.mem_map.mp asked
      exact underPrefix_of_restrict root (of_decide_eq_true (List.mem_filter.mp selected).2)
    · exact (List.not_mem_nil asked).elim
  have transition {t s : TransitionRequest m} (selected : s ∈ derivSymbolTransitions V S p π q t) :
      UnderPrefix j 0 (⟨s.band.castSucc, s.prefixValues⟩ : PacketLabel m) := by
    obtain ⟨depth, coords⟩ := derivSymbolTransitions_prefix V S p π q t selected
    have le := Fin.le_iff_val_le_val.mp depth
    exact underPrefix_of_restrict root ⟨le, fun x => coords (Fin.castLE le x) x.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l asked
    simp only [derivSymbolRequest, Finset.mem_union, List.mem_toFinset] at asked
    rcases asked with fiber | fromTransition
    · obtain ⟨_, _, inFiber⟩ := List.mem_flatMap.mp fiber
      exact mapped inFiber
    · obtain ⟨_, _, label⟩ := List.mem_flatMap.mp fromTransition
      obtain ⟨_, selected, parent⟩ := List.mem_flatMap.mp label
      obtain rfl := List.mem_singleton.mp parent
      exact transition selected
  · intro u used
    rcases List.mem_append.mp used with fiber | fromTransition
    · obtain ⟨v, _, mappedUse⟩ := List.mem_flatMap.mp fiber
      cases main : v.backgroundNode with
      | none =>
        simp only [main, List.mem_map] at mappedUse
        obtain ⟨_, selected, rfl⟩ := mappedUse
        exact mapped selected
      | some node =>
        simp only [main] at mappedUse
        exact (List.not_mem_nil mappedUse).elim
    · obtain ⟨_, _, child⟩ := List.mem_flatMap.mp fromTransition
      obtain ⟨_, selected, child⟩ := List.mem_flatMap.mp child
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      exact underPrefix_child (transition selected) a
  · intro t asked
    obtain ⟨_, _, selected⟩ := List.mem_flatMap.mp asked
    exact transition selected

#print axioms derivTailRequest_underPrefix
#print axioms derivSymbolRequest_underZeroPrefix

end Hilbert16.OwningSymbols
