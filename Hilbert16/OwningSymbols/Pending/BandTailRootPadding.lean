import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The announced roots of a band demand

Source: 04-calculus.tex:101–127,245–268,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private bandChildKeys_mem_iff childDemand childReq_isPrefix demandParts
  joinReqs_mem_labels joinReqs_mem_uses joinReqs_mem_transitions tailRequested_isPrefix
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {hp : p.val + 1 < m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D p hp π g}

private theorem tailRequested_again (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b) :
    tailRequested p π (tailRequested p π R) = tailRequested p π R := by
  classical
  simp only [tailRequested, Finset.union_assoc, Finset.union_self]

private theorem childReq_tailRequested (p : Fin m) (π : Space p.val) (a : ℝ)
    (R : PacketRequest m n k b) : childReq p π a (tailRequested p π R) = childReq p π a R := by
  classical
  have gone : ({(true, ⟨p.castSucc, π⟩), (false, ⟨p.castSucc, π⟩)} : Finset (Bool × PacketLabel m)).filter
      (fun x => InChild p π a x.2) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, ⟨deeper, _, _⟩⟩ <;> exact (lt_irrefl p.val) deeper
  unfold childReq tailRequested
  dsimp only
  rw [Finset.filter_union, gone, Finset.union_empty]

private theorem bandChildKeys_mem_tailRequested (p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (a : ℝ) :
    a ∈ bandChildKeys p (tailRequested p π R) ↔ a ∈ bandChildKeys p R := by
  classical
  rw [bandChildKeys_mem_iff, bandChildKeys_mem_iff]
  constructor
  · rintro (⟨sign, x, listed, depth, coord⟩ | others)
    · rcases Finset.mem_union.mp listed with old | root
      · exact Or.inl ⟨sign, x, old, depth, coord⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at root
        rcases root with equal | equal <;>
          exact (lt_irrefl p.val (congrArg (fun y : Bool × PacketLabel m => y.2.1.val) equal ▸ depth)).elim
    · exact Or.inr others
  · rintro (⟨sign, x, listed, depth, coord⟩ | others)
    · exact Or.inl ⟨sign, x, Finset.mem_union_left _ listed, depth, coord⟩
    · exact Or.inr others

/-- The selected band's root already lists both signed zero prefixes. -/
theorem symbolDemand_tailRequested (C : PacketCore Tag F n b) (p : Fin m) (hp : p.val + 1 < m)
    (R : PacketRequest m n k b) :
    symbolDemand C p hp (tailRequested p 0 R) = symbolDemand C p hp R := by
  classical
  have keep : ({(true, ⟨p.castSucc, 0⟩), (false, ⟨p.castSucc, 0⟩)} : Finset (Bool × PacketLabel m)).filter
      (fun x => x.2.1.val = p.val) = {(true, ⟨p.castSucc, 0⟩), (false, ⟨p.castSucc, 0⟩)} := by
    apply Finset.filter_eq_self.mpr
    intro x listed
    simp only [Finset.mem_insert, Finset.mem_singleton] at listed
    rcases listed with rfl | rfl <;> rfl
  unfold symbolDemand tailRequested
  dsimp only
  rw [Finset.filter_union, keep, Finset.union_assoc, Finset.union_self] <;> rfl

/-- Announcing the two fixed roots preserves the membership of the actual
prepared labels, uses and transitions of a band with that root demand. -/
theorem bandDemand_rootPadding_items (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (root : RE.demand (tailRequested p π R) (tailRequested_isPrefix hR) = RE.demand R hR) :
    let P := bandDemand BA RE (tailRequested p π R) (tailRequested_isPrefix hR)
    let Q := bandDemand BA RE R hR
    P.labels = Q.labels ∧ (∀ u, u ∈ P.domainUses ↔ u ∈ Q.domainUses) ∧
      (∀ t, t ∈ P.transitions ↔ t ∈ Q.transitions) := by
  have sameChild (a : ℝ) : childDemand BD a (tailRequested p π R) = childDemand BD a R := by
    unfold childDemand
    simp only [childReq_tailRequested]
  have parts (W : PacketRequest m n k b) :
      W ∈ demandParts BA RE (tailRequested p π R) (tailRequested_isPrefix hR) ↔ W ∈ demandParts BA RE R hR := by
    simp only [demandParts, root, List.mem_cons, List.mem_map, bandChildKeys_mem_tailRequested, sameChild]
  change (bandDemand BA RE (tailRequested p π R) (tailRequested_isPrefix hR)).labels =
      (bandDemand BA RE R hR).labels ∧ _
  refine ⟨Finset.ext fun x => ?_, fun u => ?_, fun t => ?_⟩
  · simp only [bandDemand, joinReqs_mem_labels, tailRequested_again, parts]
  · simp only [bandDemand, joinReqs_mem_uses, tailRequested_again, parts]
  · simp only [bandDemand, joinReqs_mem_transitions, tailRequested_again, parts]

#print axioms symbolDemand_tailRequested
#print axioms bandDemand_rootPadding_items

end Hilbert16.OwningSymbols
