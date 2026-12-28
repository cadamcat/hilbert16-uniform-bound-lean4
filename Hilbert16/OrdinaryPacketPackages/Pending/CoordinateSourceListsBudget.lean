import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. It suffices that every use of `coordinateGeneratedUses C t` is a use of
`coordinateGeneratedUses C { t with budget := B }` (then `List.mem_flatMap` keeps the same use and
the same key domains and ball, which read only the use). The pair reads only the sign, band and
prefix (`rfl`). A background child use of `t` comes from `a ∈ (sourcePrefixTruncation T sign j 0
t.budget).terms`; by `exact_terms`, `a` is a child below `max 0 t.budget + 1 ≤ max 0 B + 1`, hence a
term at the budget `B` (`max_le_max le_rfl hB`). `sourceCompleteUses` is monotone for list
membership (`List.mem_append`, `List.mem_flatMap`).
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158.
constants: none. -/

/-- A source truncation keeps each of its children when the budget grows. -/
private theorem coordinatePrefix_terms_budgetMono {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M M' : ℝ} (h : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α M').cutoff := by
    show max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0 : ℝ)) h
    linarith
  obtain ⟨h1, h2⟩ := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  exact ((sourcePrefixTruncation T sign j α M').exact_terms a).mpr ⟨h1, lt_of_lt_of_le h2 hc⟩

/-- The background child uses of a transition stay in the list at every larger budget. -/
private theorem sourceBackgroundUses_budgetMono (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m}
    (hu : u ∈ sourceBackgroundUses C t) :
    u ∈ sourceBackgroundUses C { t with budget := B } := by
  unfold sourceBackgroundUses at hu ⊢
  obtain ⟨l, hl, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨sign, hsign, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, hj, hu⟩ := List.mem_flatMap.mp hu
  by_cases matched : t.Matches sign j 0
  · have raised : ({ t with budget := B } : TransitionRequest m).Matches sign j 0 := matched
    simp only [sourceMatchingBackgroundUsesAt, if_pos matched] at hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    refine List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨sign, hsign,
      List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩⟩
    simp only [sourceMatchingBackgroundUsesAt, if_pos raised]
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr
      (coordinatePrefix_terms_budgetMono hB (Finset.mem_toList.mp ha)), rfl⟩
  · simp [sourceMatchingBackgroundUsesAt, matched] at hu

/-- The transition pair reads only the sign, the band and the prefix. -/
private theorem coordinateTransitionPair_budget (t : TransitionRequest m) (B : ℝ) :
    coordinateTransitionPair { t with budget := B } = coordinateTransitionPair t := rfl

/-- Completing a list of uses by own-band uses is monotone for membership. -/
private theorem sourceCompleteUses_mono {us vs : List (PacketDomainUse m)}
    (h : ∀ u ∈ us, u ∈ vs) {y : PacketDomainUse m}
    (hy : y ∈ sourceCompleteUses us) : y ∈ sourceCompleteUses vs := by
  unfold sourceCompleteUses at hy ⊢
  rcases List.mem_append.mp hy with hy | hy
  · exact List.mem_append_left _ (h y hy)
  · obtain ⟨u, hu, hyu⟩ := List.mem_flatMap.mp hy
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, h u hu, hyu⟩)

/-- The uses generated from a transition stay generated at every larger budget. -/
private theorem coordinateGeneratedUses_budgetMono (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {y : PacketDomainUse m}
    (hy : y ∈ coordinateGeneratedUses C t) :
    y ∈ coordinateGeneratedUses C { t with budget := B } := by
  unfold coordinateGeneratedUses at hy ⊢
  rw [coordinateTransitionPair_budget t B]
  refine sourceCompleteUses_mono ?_ hy
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact List.mem_append_left _ hu
  · exact List.mem_append_right _ (sourceBackgroundUses_budgetMono C t hB hu)

/-- A larger budget at the same sign, band and prefix lists every source-cut domain and ball of the
smaller one: the generated keys only grow, and each key keeps its domains and radius.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem coordinateSourceTransitionList_budget (C : PacketCore Tag F n b) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ coordinateSourceTransitionList C t →
        U ∈ coordinateSourceTransitionList C { t with budget := B } := by
  intro t B U hB hU
  obtain ⟨y, hy, hUy⟩ := List.mem_flatMap.mp hU
  exact List.mem_flatMap.mpr ⟨y, coordinateGeneratedUses_budgetMono C t hB hy, hUy⟩

end Hilbert16.OrdinaryPacketPackages
