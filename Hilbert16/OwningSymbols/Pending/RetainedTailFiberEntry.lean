import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.OperandFiberBeforeOwner
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The entering prefixes of derivative tail factors

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–268,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
  {p q : Fin m} {π : Space p.val} {L : PacketRequest m n k b}

private theorem mixedFiber_atPrefix {sign : Bool} {d e : Fin (m + 1)} (before : e.val ≤ d.val)
    {α : Space d.val} {f : Space d.val × Space d.val}
    (used : f ∈ mixedFiber V S p π q sign d α) :
    (f.1 ∘ Fin.castLE before, f.2 ∘ Fin.castLE before) ∈
      mixedFiber V S p π q sign e (α ∘ Fin.castLE before) := by
  have full := (finite_rawPrefixProductFiber V.tree (S q).tree sign (Nat.le_of_lt_succ d.isLt) α).mem_toFinset.mp used
  apply (finite_rawPrefixProductFiber V.tree (S q).tree sign (Nat.le_of_lt_succ e.isLt) _).mem_toFinset.mpr
  refine ⟨fun i => full.1 (Fin.castLE before i), fun i => full.2.1 (Fin.castLE before i), ?_⟩
  funext i
  exact congrFun full.2.2 (Fin.castLE before i)

/-- The factor on the tail side either agrees with the output before the
owning symbol or is in that output's finite earlier fiber. The listed
output entry therefore pays the clipped tail factor. -/
theorem derivTailFiber_entry (slot : ComplexDerivativeSlot (n + k)) {e : Fin m}
    {d : Fin (m + 1)} {sign : Bool} {x : Space d.val} {f : Space d.val × Space d.val}
    (earlier : e.val ≤ d.val) (active : p ≤ q)
    (used : f ∈ mixedFiber V S p π q sign d x) (tail : UnderPrefix p π ⟨d, f.1⟩)
    (output : (sign, (⟨e.castSucc, x ∘ Fin.castLE earlier⟩ : PacketLabel m)) ∈ L.labels)
    (zero : ∀ (i : Fin m), i < q → ∀ y : Space i.val,
      (S q).tree.children sign i y ⊆ ({0} : Set ℝ)) :
    (sign, (⟨e.castSucc, f.1 ∘ Fin.castLE earlier⟩ : PacketLabel m)) ∈
      (derivTailRequest V S p π slot L).labels := by
  classical
  by_cases owning : e.val ≤ q.val
  · rw [mixedFiber_tail_agrees_before_symbol V S p q π earlier owning zero used]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ output)
  · have deeper : q.val < e.val := lt_of_not_ge owning
    have bound : p.val ≤ e.val := (Fin.le_iff_val_le_val.mp active).trans deeper.le
    obtain ⟨_, coordinates⟩ := tail
    have inside : UnderPrefix p π (⟨e.castSucc, f.1 ∘ Fin.castLE earlier⟩ : PacketLabel m) :=
      ⟨bound, fun i => coordinates i⟩
    have clipped := mixedFiber_atPrefix V S earlier used (e := e.castSucc)
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    refine List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr output, ?_⟩
    unfold derivTailFiberLabels
    refine List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨?_, by simpa using deeper⟩, ?_⟩
    · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩)
    · exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨Finset.mem_toList.mpr clipped, by simpa using inside⟩, rfl⟩

#print axioms derivTailFiber_entry

end Hilbert16.OwningSymbols
