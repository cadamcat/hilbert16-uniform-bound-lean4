import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerDispersal
/-! # Nonnegative leading combinations under ratio domination -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- As exponent_sum_nonneg in PrefixWeightedRoomGrowth.lean: split off the
f term, discard earlier zero coefficients, and bound each later negative term
by -abs(ν l) * Z f/K. The sum hypothesis pays those terms from ν f * Z f.
Source: `02-flags.tex:581–727`; `07-regular.tex:449–455`. -/
theorem column_row_sum_nonnegative {m : ℕ} (ν : Space m) (f : Fin m)
    (Z : Fin m → ℝ) (K : ℝ) (hf : 0 < ν f)
    (hzero : ∀ l, l.val < f.val → ν l = 0)
    (hZf : 0 ≤ Z f) (hZpos : ∀ l, f < l → 0 ≤ Z l) (hK : 0 < K)
    (hdom : ∀ l, f < l → K * Z l ≤ Z f)
    (hsumK : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| ≤ ν f * K) :
    0 ≤ ∑ l, ν l * Z l := by
  classical
  have hterm : ∀ l ∈ Finset.univ.erase f, -(|ν l| * Z l) ≤ ν l * Z l := by
    intro l hl
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    by_cases hlt : l.val < f.val
    · rw [hzero l hlt]; simp
    · have hgt : f < l := Fin.lt_def.mpr (by omega)
      have hp : 0 ≤ Z l := hZpos l hgt
      have h1 : -|ν l| ≤ ν l := neg_abs_le _
      rw [show -(|ν l| * Z l) = (-|ν l|) * Z l by ring]
      exact mul_le_mul_of_nonneg_right h1 hp
  have hsum_split : ∑ l, ν l * Z l =
      ν f * Z f + ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f)]
    ring
  have hneg : -(∑ l ∈ Finset.univ.erase f, |ν l| * Z l) ≤
      ∑ l ∈ Finset.univ.erase f, ν l * Z l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hterm
  have habs_eq : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l =
      ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l := by
    have hsub : Finset.univ.filter (f < ·) ⊆ Finset.univ.erase f := by
      intro l hl
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hgt, Finset.mem_univ l⟩
    have h := Finset.sum_sdiff (f := fun l => |ν l| * Z l) hsub
    have hz : ∑ x ∈ Finset.univ.erase f \ Finset.univ.filter (f < ·), |ν x| * Z x = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_sdiff] at hl
      obtain ⟨hl1, hl2⟩ := hl
      have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
      have hnot : ¬ f < l := fun hlt =>
        hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
      have hlt : l.val < f.val := by
        have hle : l ≤ f := Fin.le_def.mpr (not_lt.mp hnot)
        exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun h => hne (Fin.ext h))
      rw [hzero l hlt]; simp
    linarith [h, hz]
  have hcoef : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤ ν f * Z f := by
    have hstep : ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * Z l ≤
        ∑ l ∈ Finset.univ.filter (f < ·), |ν l| * (Z f / K) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hgt : f < l := (Finset.mem_filter.mp hl).2
      have hZl : Z l ≤ Z f / K := by
        rw [le_div_iff₀ hK]
        linarith [hdom l hgt]
      exact mul_le_mul_of_nonneg_left hZl (abs_nonneg _)
    refine hstep.trans ?_
    rw [← Finset.sum_mul]
    have hZk : 0 ≤ Z f / K := div_nonneg hZf hK.le
    refine (mul_le_mul_of_nonneg_right hsumK hZk).trans ?_
    have hcancel : (ν f * K) * (Z f / K) = ν f * Z f := by
      field_simp
    rw [hcancel]
  have h2 : ∑ l ∈ Finset.univ.erase f, |ν l| * Z l ≤ ν f * Z f := by
    rw [habs_eq]; exact hcoef
  linarith [hsum_split, hneg, h2]

end Hilbert16.OneRateLayers
