import Mathlib.Topology.MetricSpace.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
/-! # Selecting all finite height comparisons on one subsequence -/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

universe u v

/-- Finitely many families of predicates can each be selected either at one
fixed witness or eventually against every witness. The return time in the
second alternative may depend on the witness. -/
theorem finite_eventual_selection {ι : Type u} {β : Type v}
    (s : Finset ι) (P : ι → β → ℕ → Prop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s,
      (∃ b, ∀ᶠ q in atTop, P i b (σ q)) ∨
      (∀ b, ∀ᶠ q in atTop, ¬ P i b (σ q)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨σ, hσ, hselected⟩ := ih
    by_cases h : ∃ b, ∃ᶠ q in atTop, P a b (σ q)
    · obtain ⟨b, hb⟩ := h
      obtain ⟨τ, hτ, hvalues⟩ := extraction_of_frequently_atTop hb
      refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl ⟨b, Eventually.of_forall hvalues⟩
      · rcases hselected i hi with ⟨c, hc⟩ | hc
        · exact Or.inl ⟨c, hτ.tendsto_atTop.eventually hc⟩
        · exact Or.inr (fun c => hτ.tendsto_atTop.eventually (hc c))
    · refine ⟨σ, hσ, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr (fun b => not_frequently.mp (fun hb => h ⟨b, hb⟩))
      · exact hselected i hi

/-- All ordered pairs have a fixed finite exponential comparison or are
separated by every fixed exponential iterate on one selected subsequence.
Source: 02-flags.tex:17–23,51–71. -/
theorem exists_heightSeparated_subsequence {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), HeightSeparated (A.reindex σ hσ) := by
  classical
  obtain ⟨σ, hσ, hdecide⟩ := finite_eventual_selection
    (Finset.univ : Finset (Fin m × Fin m))
    (fun p N q => A.scale q p.1 ≤ (Real.exp^[N]) (A.scale q p.2))
  refine ⟨σ, hσ, ?_⟩
  intro i j hij
  rcases hdecide (i, j) (Finset.mem_univ _) with h | h
  · left
    refine ⟨h, ⟨0, ?_⟩⟩
    filter_upwards [hσ.tendsto_atTop.eventually ((A.hierarchy i j hij).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with q hq
    change A.scale (σ q) j ≤ A.scale (σ q) i
    simpa only [one_mul] using ((div_lt_iff₀ (A.positive (σ q) i)).mp hq).le
  · exact Or.inr (fun N => (h N).mono (fun _ hq => lt_of_not_ge hq))

/-- An all-free family becomes saturated once its height comparisons are
selected. Source: 02-flags.tex:51–61,155–156. -/
theorem exists_saturated_subsequence_all_free {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hfree : ∀ i, i ∈ Set.range F.freeNode) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), Saturated (A.reindex σ hσ) := by
  obtain ⟨σ, hσ, hselected⟩ := exists_heightSeparated_subsequence A
  refine ⟨σ, hσ, hselected, ?_⟩
  intro i j hi
  exact (hi (hfree i)).elim

end Hilbert16.PackageProofs.FiniteSaturation
