import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Anchor asymptotics for current widths

At the reference anchors the width `ρ = exp(-∑ α_i Z_i - B)` is dominated by
its first nonzero scale. Hence `ρ → 0`, every scale at or below the first
scale of the width is `O(1 + |log ρ|)`, and a two-sided moderate monomial has
no exponent above that first scale.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {F : FlagSignature m k}

/-- In a linear combination of hierarchical scales whose coefficients vanish
before `i₀`, the `i₀` term dominates. -/
theorem flag_dominant (A : FlagSequence F) (γ : Space m) (i₀ : Fin m)
    (hzero : ∀ i, i < i₀ → γ i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, |∑ i, γ i * A.scale q i - γ i₀ * A.scale q i₀| ≤ ε * A.scale q i₀ := by
  set M := 1 + ∑ i, |γ i| with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ i, |γ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  set δ := ε / M
  have hδ : 0 < δ := div_pos hε hM0
  have hall : ∀ᶠ q in atTop, ∀ i, i₀ < i → A.scale q i ≤ δ * A.scale q i₀ := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : i₀ < i
    · have ht := A.hierarchy i₀ i h
      filter_upwards [ht.eventually (ge_mem_nhds hδ)] with q hq _
      have hpos := A.positive q i₀
      rwa [div_le_iff₀ hpos] at hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  filter_upwards [hall] with q hq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
  have hpos := A.positive q i₀
  have hterm : ∀ i ∈ Finset.univ.erase i₀, |γ i * A.scale q i| ≤ |γ i| * (δ * A.scale q i₀) := by
    intro i hi
    rw [abs_mul, abs_of_pos (A.positive q i)]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hzero i h]; simp
    · exact absurd h (Finset.ne_of_mem_erase hi)
    · exact mul_le_mul_of_nonneg_left (hq i h) (abs_nonneg _)
  calc |∑ i ∈ Finset.univ.erase i₀, γ i * A.scale q i|
      ≤ ∑ i ∈ Finset.univ.erase i₀, |γ i * A.scale q i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.univ.erase i₀, |γ i| * (δ * A.scale q i₀) := Finset.sum_le_sum hterm
    _ ≤ ∑ i, |γ i| * (δ * A.scale q i₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => by positivity)
    _ = (∑ i, |γ i|) * δ * A.scale q i₀ := by rw [← Finset.sum_mul]; ring
    _ ≤ M * δ * A.scale q i₀ := by
        gcongr; linarith
    _ = ε * A.scale q i₀ := by
        rw [show δ = ε / M from rfl]; field_simp

section Chart

variable (C : CurrentScaleChart F n) (W : CurrentWidth C)

end Chart

end Hilbert16.EliminationNumerics
