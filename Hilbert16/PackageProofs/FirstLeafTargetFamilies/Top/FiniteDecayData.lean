import Hilbert16.Blueprint.PacketTests
/-!
# Common data for finitely many exponential estimates

The constants and positive precisions may depend on the child. Their
finite collection has a common bound and precision, and the concatenated
threshold retains all its original permitted expressions.
Source: 03-separation.tex:1080–1092,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint

/-- A finite collection of decay data has common positive constants and
one allowed threshold containing every original comparison. -/
theorem leaf_finite_decay_data {m : ℕ} (paid : Finset ℝ)
    (K c : ℝ → ℝ) (H : ℝ → RateThreshold m) (base : RateThreshold m)
    (hK : ∀ t ∈ paid, 0 < K t) (hc : ∀ t ∈ paid, 0 < c t)
    (hH : ∀ t ∈ paid, ∀ e ∈ (H t).comparisons,
      ∃ s ∈ base.comparisons, e.1 = s.1) :
    ∃ (K₀ c₀ : ℝ) (H₀ : RateThreshold m), 0 < K₀ ∧ 0 < c₀ ∧
      (∀ e ∈ H₀.comparisons, ∃ s ∈ base.comparisons, e.1 = s.1) ∧
      ∀ t ∈ paid, K t ≤ K₀ ∧ c₀ ≤ c t ∧ (H t).comparisons ⊆ H₀.comparisons := by
  classical
  revert hK hc hH
  induction paid using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact ⟨1, 1, ⟨[]⟩, zero_lt_one, zero_lt_one, by simp, by simp⟩
  | @insert t paid ht ih =>
    intro hK hc hH
    obtain ⟨K₀, c₀, H₀, hK₀, hc₀, hH₀, hdata⟩ := ih
      (fun s hs => hK s (Finset.mem_insert_of_mem hs))
      (fun s hs => hc s (Finset.mem_insert_of_mem hs))
      (fun s hs => hH s (Finset.mem_insert_of_mem hs))
    refine ⟨max (K t) K₀, min (c t) c₀,
      ⟨(H t).comparisons ++ H₀.comparisons⟩,
      lt_max_of_lt_right hK₀, lt_min (hc t (Finset.mem_insert_self _ _)) hc₀, ?_, ?_⟩
    · intro e he
      exact (List.mem_append.mp he).elim
        (hH t (Finset.mem_insert_self _ _) e) (hH₀ e)
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨le_max_left _ _, min_le_left _ _, fun _ he => List.mem_append_left _ he⟩
      · have h := hdata s hs
        exact ⟨h.1.trans (le_max_right _ _), (min_le_right _ _).trans h.2.1,
          fun _ he => List.mem_append_right _ (h.2.2 he)⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
