import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
/-! # Background transition uses at a larger budget -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A source truncation keeps each of its children when the budget grows.
`exact_terms` reads the children below the cutoff `max 0 M + 1`, and that
cutoff is monotone in the budget. -/
private theorem backgroundUses_prefix_mono {m n : ℕ} {b : Space n}
    {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M M' : ℝ} (hM : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α M').cutoff := by
    show max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0 : ℝ)) hM
    linarith
  obtain ⟨hchild, hlt⟩ := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  exact ((sourcePrefixTruncation T sign j α M').exact_terms a).mpr
    ⟨hchild, lt_of_lt_of_le hlt hc⟩

/-- Raising only a transition's budget retains all its background uses.
Source: 04-calculus.tex:292–306,315–354. -/
theorem backgroundTransitionUses_budget_mono {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B)
    {u : PacketDomainUse m} (hu : u ∈ backgroundTransitionUses C γ t) :
    u ∈ backgroundTransitionUses C γ { t with budget := B } := by
  unfold backgroundTransitionUses at hu ⊢
  simp only [List.mem_append] at hu ⊢
  rcases hu with zero | factor
  · obtain ⟨l, hl, member⟩ := List.mem_flatMap.mp zero
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
    exact Or.inl (List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨a,
      Finset.mem_toList.mpr (backgroundUses_prefix_mono hB (Finset.mem_toList.mp ha)), rfl⟩⟩)
  · obtain ⟨f, hf, member⟩ := List.mem_flatMap.mp factor
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
    exact Or.inr (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨a,
      Finset.mem_toList.mpr (backgroundUses_prefix_mono hB (Finset.mem_toList.mp ha)), rfl⟩⟩)

end Hilbert16.ExponentialMonomial
