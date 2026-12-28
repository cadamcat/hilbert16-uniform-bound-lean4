import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RayDefs
/-!
# Ray integrals along a common edge
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/-- Two rays in the same direction `e`, the second starting at the point `V + d e` of the first and ending at the same
point `V + R e`, differ by the initial piece of length `d` of the first. -/
theorem sectorRay_sub_of_common_edge (f : ℂ → ℂ) (V e : ℂ) {r₀ R d : ℝ} (hd : 0 ≤ d) (hR : r₀ + d ≤ R)
    (hi : IntervalIntegrable (fun ρ : ℝ => f (V + (ρ : ℂ) * e) * e) MeasureTheory.volume r₀ R) :
    sectorRay f V e r₀ R - sectorRay f (V + (d : ℂ) * e) e r₀ (R - d) = sectorRay f V e r₀ (r₀ + d) := by
  have h1 : r₀ ≤ r₀ + d := le_add_of_nonneg_right hd
  have hR' : r₀ ≤ R := le_trans h1 hR
  have hshift : sectorRay f (V + (d : ℂ) * e) e r₀ (R - d)
      = ∫ ρ : ℝ in r₀ + d..R, f (V + (ρ : ℂ) * e) * e := by
    have hstep : sectorRay f (V + (d : ℂ) * e) e r₀ (R - d)
        = ∫ ρ : ℝ in r₀..R - d, f (V + ((ρ + d : ℝ) : ℂ) * e) * e := by
      simp only [sectorRay]
      refine intervalIntegral.integral_congr (fun ρ _ => ?_)
      refine congrArg (fun z => z * e) (congrArg f ?_)
      push_cast
      ring
    rw [hstep, intervalIntegral.integral_comp_add_right (fun ρ : ℝ => f (V + (ρ : ℂ) * e) * e) d,
      show R - d + d = R by ring]
  have hmono₁ : IntervalIntegrable (fun ρ : ℝ => f (V + (ρ : ℂ) * e) * e) MeasureTheory.volume r₀ (r₀ + d) :=
    hi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hR'⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨h1, hR⟩)))
  have hmono₂ : IntervalIntegrable (fun ρ : ℝ => f (V + (ρ : ℂ) * e) * e) MeasureTheory.volume (r₀ + d) R :=
    hi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨h1, hR⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨hR', le_rfl⟩)))
  have hsum := intervalIntegral.integral_add_adjacent_intervals hmono₁ hmono₂
  rw [hshift]
  simp only [sectorRay]
  rw [← hsum]
  ring

end Hilbert16.MixedLayers
