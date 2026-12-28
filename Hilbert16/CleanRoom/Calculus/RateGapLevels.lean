import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.Targets
/-! # All the rate and gap comparisons at one level

The numerical rate and gap expressions are finitely many: the band logarithms, the band speeds and the gaps of two
logarithms or of two speeds. Asking all of them at one level gives one threshold of rates and gaps, and every threshold of
rates and gaps whose levels are at most that level is ready wherever it is. So countably many levels serve every threshold
of rates and gaps.
Source: `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- The rate and gap comparisons of all bands and pairs of bands at one level. Source: `04-calculus.tex:59–72`. -/
def rateGapLevel (m : ℕ) (L : ℝ) : RateThreshold m :=
  ⟨(List.finRange m).map (fun j => (RateExpression.logarithm j, L)) ++
    (List.finRange m).map (fun j => (RateExpression.speed j, L)) ++
    ((List.finRange m ×ˢ List.finRange m).filter fun p => decide (p.1 < p.2)).map
      (fun p => (RateExpression.add (.logarithm p.1) (.mul (.constant (-1)) (.logarithm p.2)), L)) ++
    ((List.finRange m ×ˢ List.finRange m).filter fun p => decide (p.1 < p.2)).map
      (fun p => (RateExpression.add (.speed p.1) (.mul (.constant (-1)) (.speed p.2)), L))⟩

/-- The comparisons at one level are rate and gap comparisons. -/
theorem rateGapLevel_rateGap (L : ℝ) : ∀ e ∈ (rateGapLevel m L).comparisons, RateGapExpression e.1 := by
  intro e held
  simp only [rateGapLevel, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at held
  rcases held with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨p, lt, rfl⟩) | ⟨p, lt, rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p.1, p.2, lt.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p.1, p.2, lt.2, rfl⟩))

/-- A rate or gap expression is compared at every level. -/
theorem mem_rateGapLevel {e : RateExpression m} (shape : RateGapExpression e) (L : ℝ) :
    (e, L) ∈ (rateGapLevel m L).comparisons := by
  have pair (i j : Fin m) : (i, j) ∈ List.finRange m ×ˢ List.finRange m :=
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  simp only [rateGapLevel, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  rcases shape with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, lt, rfl⟩ | ⟨i, j, lt, rfl⟩
  · exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · exact Or.inl (Or.inr ⟨(i, j), ⟨pair i j, lt⟩, rfl⟩)
  · exact Or.inr ⟨(i, j), ⟨pair i j, lt⟩, rfl⟩

/-- A threshold of rates and gaps with levels at most one level is ready wherever all comparisons at that level are. -/
theorem _root_.Hilbert16.Blueprint.RateThreshold.ready_of_rateGapLevel {H : RateThreshold m} (shape : ∀ e ∈ H.comparisons, RateGapExpression e.1)
    {L : ℝ} (low : ∀ e ∈ H.comparisons, e.2 ≤ L) {P : FreePath F} {u : ℝ} (ready : (rateGapLevel m L).Ready P u) :
    H.Ready P u := fun e held => (low e held).trans (ready _ (mem_rateGapLevel (shape e held) L))

/-- The levels of a threshold are at most one natural number. -/
theorem _root_.Hilbert16.Blueprint.RateThreshold.exists_level (H : RateThreshold m) : ∃ L : ℕ, ∀ e ∈ H.comparisons, e.2 ≤ L := by
  obtain ⟨comparisons⟩ := H
  induction comparisons with
  | nil => exact ⟨0, fun e held => (List.not_mem_nil held).elim⟩
  | cons d rest ih =>
    obtain ⟨L, low⟩ := ih
    refine ⟨max L ⌈d.2⌉₊, fun e held => ?_⟩
    rcases List.mem_cons.mp held with rfl | later
    · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    · exact (low e later).trans (by exact_mod_cast le_max_left _ _)

/-- Every threshold of rates and gaps is ready wherever all comparisons at some natural level are. -/
theorem _root_.Hilbert16.Blueprint.RateThreshold.exists_rateGapLevel {H : RateThreshold m} (shape : ∀ e ∈ H.comparisons, RateGapExpression e.1) :
    ∃ L : ℕ, ∀ (P : FreePath F) (u : ℝ), (rateGapLevel m L).Ready P u → H.Ready P u := by
  obtain ⟨L, low⟩ := H.exists_level
  exact ⟨L, fun _ _ ready => Hilbert16.Blueprint.RateThreshold.ready_of_rateGapLevel shape low ready⟩

#print axioms rateGapLevel_rateGap
#print axioms mem_rateGapLevel
#print axioms Hilbert16.Blueprint.RateThreshold.ready_of_rateGapLevel
#print axioms Hilbert16.Blueprint.RateThreshold.exists_level
#print axioms Hilbert16.Blueprint.RateThreshold.exists_rateGapLevel

end Hilbert16.CleanRoom
