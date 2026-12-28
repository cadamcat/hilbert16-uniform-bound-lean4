import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
/-! # Prefixes of requests in sums of tails

Source: 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected labels, uses and transition parents descend from a fixed prefix. -/
structure RequestUnderPrefix (i : Fin m) (π : Space i.val) (R : PacketRequest m n k b) : Prop where
  labels : ∀ l ∈ R.labels, UnderPrefix i π l.2
  uses : ∀ u ∈ R.domainUses, UnderPrefix i π u.label
  transitions : ∀ t ∈ R.transitions, UnderPrefix i π ⟨t.band.castSucc, t.prefixValues⟩

theorem underPrefix_child {i j : Fin m} {π : Space i.val} {α : Space j.val}
    (parent : UnderPrefix i π ⟨j.castSucc, α⟩) (a : ℝ) :
    UnderPrefix i π (PacketLabel.child j α a) := by
  obtain ⟨depth, coordinates⟩ := parent
  refine ⟨Nat.le_succ_of_le depth, fun x => ?_⟩
  have within : x.val < j.val := x.isLt.trans_le depth
  have index : (⟨x.val, x.isLt.trans_le (Nat.le_succ_of_le depth)⟩ : Fin (j.val + 1)) =
      (⟨x.val, within⟩ : Fin j.val).castSucc := rfl
  change (PacketLabel.child j α a).2 ⟨x.val, x.isLt.trans_le (Nat.le_succ_of_le depth)⟩ = π x
  unfold PacketLabel.child
  dsimp only
  rw [index, Fin.snoc_castSucc]
  exact coordinates x

/-- Summand requests keep the original prefix, including the children used in each cut. -/
theorem summandRequest_underPrefix (V₁ V₂ : PacketAtlas Tag F n b)
    {i : Fin m} {π : Space i.val} {R : PacketRequest m n k b} (h : RequestUnderPrefix i π R) :
    RequestUnderPrefix i π (summandRequest V₁ V₂ R) := by
  refine ⟨h.labels, ?_, ?_⟩
  · intro u used
    simp only [summandRequest, List.mem_append] at used
    rcases used with asked | cut
    · exact h.uses u asked
    · obtain ⟨t, ht, child⟩ := List.mem_flatMap.mp cut
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp child
      exact underPrefix_child (h.transitions t ht) a
  · intro t asked
    obtain ⟨origin, listed, rfl⟩ := List.mem_map.mp asked
    exact h.transitions origin listed

#print axioms summandRequest_underPrefix

end Hilbert16.OwningSymbols
