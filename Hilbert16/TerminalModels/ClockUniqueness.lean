import Hilbert16.Rotation.CompactUniqueness
import Hilbert16.TerminalModels.ConnectorNormalization
/-! # Uniqueness after a regular change of clock -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common continuous time factor preserves uniqueness along two compact
trajectories in the differentiability domain of an autonomous field. -/
theorem eqOn_compact_scaled_solutions {F : E → E} {D : Set E}
    (hF : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
    {x y : ℝ → E} {c : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn c (Icc a b))
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (c t • F (x t)) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (c t • F (y t)) t)
    (hxD : ∀ t ∈ Icc a b, x t ∈ D)
    (hyD : ∀ t ∈ Icc a b, y t ∈ D)
    (hstart : x a = y a) : EqOn x y (Icc a b) := by
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  let K : Set E := x '' Icc a b ∪ y '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  have hKD : K ⊆ D := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hxD t ht
    · exact hyD t ht
  have hlocal : LocallyLipschitzOn K F := by
    intro z hz
    obtain ⟨L, U, hU, hL⟩ := (hF z (hKD hz)).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hlocal.exists_lipschitzOnWith_of_compact hK
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.nnnorm
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : ‖c t‖₊ ≤ M :=
    hM ⟨t, ht, rfl⟩
  have hLip (t : ℝ) (ht : t ∈ Ico a b) :
      LipschitzOnWith (M * L) (fun z => c t • F z) K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    calc
      dist (c t • F z) (c t • F w) = ‖c t‖ * dist (F z) (F w) := by
        simp only [dist_eq_norm, ← smul_sub, norm_smul]
      _ ≤ ‖c t‖ * ((L : ℝ) * dist z w) :=
        mul_le_mul_of_nonneg_left (hL.dist_le_mul z hz w hw) (norm_nonneg _)
      _ ≤ ((M * L : NNReal) : ℝ) * dist z w := by
        have hb : ‖c t‖ ≤ (M : ℝ) := hbound t (Ico_subset_Icc_self ht)
        simp only [NNReal.coe_mul]
        nlinarith [mul_nonneg L.coe_nonneg (dist_nonneg (x := z) (y := w))]
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun t z => c t • F z) (s := fun _ => K) hLip
    hxc (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hstart

#print axioms eqOn_compact_scaled_solutions

end Hilbert16.TerminalModels
