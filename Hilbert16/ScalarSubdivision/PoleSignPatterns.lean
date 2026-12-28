import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoefficientStrata
import Hilbert16.ScalarSubdivision.ConjugateGrouping
import Hilbert16.ScalarSubdivision.ConjugatePoleMultisets
/-! # Fixed real-root and conjugate-pair index sets on sign strata -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

structure FixedPoleHalfplanes {α : Type} {q : ℕ} (B : Set α) (poles : Fin q → α → ℂ) where
  realIndices : Finset (Fin q)
  upperIndices : Finset (Fin q)
  real_iff : ∀ p ∈ B, ∀ k, k ∈ realIndices ↔ (poles k p).im = 0
  upper_iff : ∀ p ∈ B, ∀ k, k ∈ upperIndices ↔ 0 < (poles k p).im

def fixedPoleHalfplanes {α : Type} {q : ℕ} (B : Set α) (poles : Fin q → α → ℂ)
    (hsign : ∀ k, HasConstantSign (fun p => (poles k p).im) B) : FixedPoleHalfplanes B poles := by
  classical
  refine {
    realIndices := Finset.univ.filter (fun k => ∀ p ∈ B, (poles k p).im = 0)
    upperIndices := Finset.univ.filter (fun k => ∀ p ∈ B, 0 < (poles k p).im)
    real_iff := ?_
    upper_iff := ?_ }
  · intro p hp k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h p hp
    · intro hzero x hx
      rcases hsign k with h | h | h
      · exact False.elim ((ne_of_lt (h p hp)) hzero)
      · exact h x hx
      · exact False.elim ((ne_of_gt (h p hp)) hzero)
  · intro p hp k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h p hp
    · intro hpos x hx
      rcases hsign k with h | h | h
      · exact False.elim (lt_irrefl 0 (hpos.trans (h p hp)))
      · exact False.elim (ne_of_gt hpos (h p hp))
      · exact h x hx

theorem FixedPoleHalfplanes.real_multiset {α : Type} {q : ℕ} {B : Set α}
    {poles : Fin q → α → ℂ} (G : FixedPoleHalfplanes B poles) (p : α) (hp : p ∈ B) :
    realPoleMultiset (poleTupleMultiset (fun k => poles k p)) =
      G.realIndices.val.map (fun k => poles k p) := by
  classical
  unfold realPoleMultiset poleTupleMultiset
  rw [Multiset.filter_map]
  have hset : Finset.univ.filter (fun k => (poles k p).im = 0) = G.realIndices := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (G.real_iff p hp k).symm
  change (Finset.univ.filter (fun k => (poles k p).im = 0)).val.map (fun k => poles k p) = _
  rw [hset]

theorem FixedPoleHalfplanes.upper_multiset {α : Type} {q : ℕ} {B : Set α}
    {poles : Fin q → α → ℂ} (G : FixedPoleHalfplanes B poles) (p : α) (hp : p ∈ B) :
    upperPoleMultiset (poleTupleMultiset (fun k => poles k p)) =
      G.upperIndices.val.map (fun k => poles k p) := by
  classical
  unfold upperPoleMultiset poleTupleMultiset
  rw [Multiset.filter_map]
  have hset : Finset.univ.filter (fun k => 0 < (poles k p).im) = G.upperIndices := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (G.upper_iff p hp k).symm
  change (Finset.univ.filter (fun k => 0 < (poles k p).im)).val.map (fun k => poles k p) = _
  rw [hset]

/-- The real-root indices and upper-half-plane representatives are fixed
on the whole base, and every repeated conjugate pair is retained.
Source: 09-subdivision.tex:158–170,223–233. -/
theorem FixedPoleHalfplanes.product_grouping {α : Type} {q : ℕ} {B : Set α}
    {poles : Fin q → α → ℂ} (G : FixedPoleHalfplanes B poles) (p : α) (hp : p ∈ B)
    (hs : (poleTupleMultiset (fun k => poles k p)).map (starRingEnd ℂ) =
      poleTupleMultiset (fun k => poles k p)) (f : ℂ → ℂ) :
    (∏ k, f (poles k p)) = (∏ k ∈ G.realIndices, f (poles k p)) *
      ∏ k ∈ G.upperIndices, (f (poles k p) * f ((starRingEnd ℂ) (poles k p))) := by
  have h := conjugate_multiset_product_grouping (poleTupleMultiset (fun k => poles k p)) hs f
  rw [G.real_multiset p hp, G.upper_multiset p hp] at h
  simp only [poleTupleMultiset, Multiset.map_map, Function.comp_def] at h
  exact h

#print axioms fixedPoleHalfplanes
#print axioms FixedPoleHalfplanes.product_grouping

end Hilbert16.ScalarSubdivision
