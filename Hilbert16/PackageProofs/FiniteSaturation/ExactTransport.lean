import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteSaturation.HeightBounds
import Hilbert16.PackageProofs.FiniteSaturation.LogComparisons
/-! # Exact comparison transport and coefficient composition -/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

universe u v w

/-- Exact retained values transport their finite height over the same
subsequence. Source: 02-flags.tex:120–158. -/
theorem retained_height_bound {f g T : ℕ → ℝ} {N : ℕ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (heq : ∀ q, g q = f (σ q))
    (h : HeightBound f T N) : HeightBound g (T ∘ σ) N := by
  have hg : g = f ∘ σ := funext heq
  rw [hg]
  exact h.subsequence σ hσ

/-- Exact retained values transport a negligible logarithmic ratio.
Source: 02-flags.tex:120–158. -/
theorem retained_smallLog {f g T : ℕ → ℝ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (heq : ∀ q, g q = f (σ q))
    (h : SmallLog f T) : SmallLog g (T ∘ σ) := by
  have hg : g = f ∘ σ := funext heq
  rw [hg]
  exact h.subsequence σ hσ

/-- Exact retained values transport a positive logarithmic lower bound.
Source: 02-flags.tex:120–158. -/
theorem retained_lowerLog {f g T : ℕ → ℝ}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (heq : ∀ q, g q = f (σ q))
    (h : LowerLog f T) : LowerLog g (T ∘ σ) := by
  have hg : g = f ∘ σ := funext heq
  rw [hg]
  exact h.subsequence σ hσ

/-- Zero coefficients at new nodes compose along exact retained rows.
Source: 02-flags.tex:120–158. -/
theorem no_new_terms_comp {α : Type u} {β : Type v} {γ : Type w}
    (e : α → β) (f : β → γ) (b : β → β → ℝ) (c : γ → γ → ℝ)
    (P : α → Prop) (Q : β → Prop)
    (hdependent : ∀ i, P i → Q (e i))
    (hrow : ∀ i, Q i → ∀ j, c (f i) (f j) = b i j)
    (hzeroE : ∀ i, P i → ∀ j, j ∉ Set.range e → b (e i) j = 0)
    (hzeroD : ∀ i, Q i → ∀ j, j ∉ Set.range f → c (f i) j = 0)
    (i : α) (hi : P i) (j : γ) (hj : j ∉ Set.range (f ∘ e)) :
    c (f (e i)) j = 0 := by
  classical
  by_cases hold : j ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hold
    rw [hrow (e i) (hdependent i hi)]
    apply hzeroE i hi
    rintro ⟨l, hl⟩
    exact hj ⟨l, congrArg f hl⟩
  · exact hzeroD (e i) (hdependent i hi) j hold

/-- Retained scale values give exactly the old height comparison on the
selected subsequence. Source: 02-flags.tex:17–23,120–158. -/
theorem retained_sameHeight {m k M K : ℕ} {F : FlagSignature m k}
    {G : FlagSignature M K} (A : FlagSequence F) (B : FlagSequence G)
    (e : Fin m → Fin M) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (heq : ∀ q i, B.scale q (e i) = A.scale (σ q) i) (i j : Fin m) :
    SameHeight B (e i) (e j) ↔ SameHeight (A.reindex σ hσ) i j := by
  simp only [SameHeight, heq, FlagSequence.reindex]

/-- Selected old blocks stay distinct after exact scale insertion.
Source: 02-flags.tex:17–23,120–158,179–183. -/
theorem retained_selected_height_iff {m k M K : ℕ} {F : FlagSignature m k}
    {G : FlagSignature M K} (A : FlagSequence F) (B : FlagSequence G)
    (e : Fin m → Fin M) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (heq : ∀ q i, B.scale q (e i) = A.scale (σ q) i)
    (hA : HeightSeparated A) (i j : Fin m) :
    SameHeight B (e i) (e j) ↔ SameHeight A i j := by
  rw [retained_sameHeight A B e σ hσ heq]
  exact SelectedHeightComparisons.sameHeight_iff hA σ hσ i j

end Hilbert16.PackageProofs.FiniteSaturation
