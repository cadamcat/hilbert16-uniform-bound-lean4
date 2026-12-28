import Hilbert16.ScalarSubdivision.RadiusList
/-! # A dominant numerator term away from all balance radii -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem positive_power_le_base {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {n : ℕ} (hn : 0 < n) : x ^ n ≤ x := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (ih (Nat.succ_pos _)) hx).trans (by nlinarith)

def numeratorTerm {N : ℕ} (c : Fin (N + 1) → ℝ) (u : ℝ) (l : Fin (N + 1)) : ℝ :=
  |c l| * u ^ l.val

theorem numeratorTerm_positive {N : ℕ} (c : Fin (N + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) (l : Fin (N + 1)) (hl : c l ≠ 0) :
    0 < numeratorTerm c u l := mul_pos (abs_pos.mpr hl) (pow_pos hu _)

theorem numeratorTerm_ratio {N : ℕ} (c : Fin (N + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) (l r : Fin (N + 1)) (hlr : l < r) (hr : c r ≠ 0) :
    numeratorTerm c u l / numeratorTerm c u r =
      (balanceRadius c (l, r) / u) ^ (r.val - l.val) := by
  have hpow : u ^ r.val = u ^ l.val * u ^ (r.val - l.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlr)]
  rw [numeratorTerm, numeratorTerm, div_pow, balanceRadius_pow c l r hlr, abs_div, hpow]
  field_simp [abs_ne_zero.mpr hr, ne_of_gt hu]

theorem numeratorTerm_ratio_reverse {N : ℕ} (c : Fin (N + 1) → ℝ)
    {u : ℝ} (hu : 0 < u) (l r : Fin (N + 1)) (hlr : l < r) (hr : c r ≠ 0) :
    numeratorTerm c u r / numeratorTerm c u l =
      (u / balanceRadius c (l, r)) ^ (r.val - l.val) := by
  calc
    numeratorTerm c u r / numeratorTerm c u l =
        (numeratorTerm c u l / numeratorTerm c u r)⁻¹ := (inv_div _ _).symm
    _ = (u / balanceRadius c (l, r)) ^ (r.val - l.val) := by
      rw [numeratorTerm_ratio c hu l r hlr hr, ← inv_pow, inv_div]

theorem numeratorTerms_separated {N : ℕ} (c : Fin (N + 1) → ℝ)
    {u δ : ℝ} (hu : 0 < u) (hδ : δ < 1) (l r : Fin (N + 1))
    (hlr : l < r) (hr : c r ≠ 0)
    (hfar : balanceRadius c (l, r) / u < δ ∨ u / balanceRadius c (l, r) < δ) :
    numeratorTerm c u l / numeratorTerm c u r < δ ∨
      numeratorTerm c u r / numeratorTerm c u l < δ := by
  have hρ : 0 ≤ balanceRadius c (l, r) := Real.rpow_nonneg (abs_nonneg _) _
  have hn : 0 < r.val - l.val := Nat.sub_pos_of_lt hlr
  rcases hfar with h | h
  · left
    rw [numeratorTerm_ratio c hu l r hlr hr]
    exact (positive_power_le_base (div_nonneg hρ hu.le) (h.trans hδ).le hn).trans_lt h
  · right
    rw [numeratorTerm_ratio_reverse c hu l r hlr hr]
    exact (positive_power_le_base (div_nonneg hu.le hρ) (h.trans hδ).le hn).trans_lt h

theorem exists_dominant_weight {M : ℕ} (w : Fin M → ℝ) {δ : ℝ}
    (hδpos : 0 < δ) (hδ : δ < 1) (hnonneg : ∀ l, 0 ≤ w l)
    (hne : ∃ l, 0 < w l)
    (hsep : ∀ l r, l ≠ r → 0 < w l → 0 < w r → w l / w r < δ ∨ w r / w l < δ) :
    ∃ r, 0 < w r ∧ ∀ l, l ≠ r → w l / w r < δ := by
  classical
  obtain ⟨j, hj⟩ := hne
  obtain ⟨r, _, hmax⟩ := Set.exists_max_image univ w (Set.finite_univ) ⟨j, mem_univ j⟩
  have hr : 0 < w r := hj.trans_le (hmax j (mem_univ j))
  refine ⟨r, hr, fun l hl => ?_⟩
  by_cases hzero : w l = 0
  · simpa only [hzero, zero_div] using hδpos
  · have hlpos : 0 < w l := lt_of_le_of_ne (hnonneg l) (Ne.symm hzero)
    rcases hsep l r hl hlpos hr with h | h
    · exact h
    · have hlt : w r < w l := (div_lt_one hlpos).mp (h.trans hδ)
      exact False.elim (not_lt_of_ge (hmax l (mem_univ l)) hlt)

/-- Far alternatives for every balance radius force one nonzero term
to dominate every other term by the same small ratio.
Source: 09-subdivision.tex:213–223. -/
theorem exists_dominant_numeratorTerm {N : ℕ} (c : Fin (N + 1) → ℝ)
    {u δ : ℝ} (hu : 0 < u) (hδpos : 0 < δ) (hδ : δ < 1)
    (hne : ∃ l, c l ≠ 0)
    (hfar : ∀ l r, l < r → c l ≠ 0 → c r ≠ 0 →
      balanceRadius c (l, r) / u < δ ∨ u / balanceRadius c (l, r) < δ) :
    ∃ r, c r ≠ 0 ∧ ∀ l, l ≠ r → numeratorTerm c u l / numeratorTerm c u r < δ := by
  have hw : ∃ l, 0 < numeratorTerm c u l := by
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, numeratorTerm_positive c hu l hl⟩
  obtain ⟨r, hr, hdom⟩ := exists_dominant_weight (numeratorTerm c u) hδpos hδ
    (fun l => mul_nonneg (abs_nonneg _) (pow_nonneg hu.le _)) hw (by
      intro l r hl hlpos hrpos
      have hln : c l ≠ 0 := by intro hz; simp [numeratorTerm, hz] at hlpos
      have hrn : c r ≠ 0 := by intro hz; simp [numeratorTerm, hz] at hrpos
      rcases lt_or_gt_of_ne hl with h | h
      · exact numeratorTerms_separated c hu hδ l r h hrn (hfar l r h hln hrn)
      · exact (numeratorTerms_separated c hu hδ r l h hln (hfar r l h hrn hln)).symm)
  refine ⟨r, ?_, hdom⟩
  intro hz
  simp [numeratorTerm, hz] at hr

#print axioms numeratorTerm_ratio
#print axioms exists_dominant_weight
#print axioms exists_dominant_numeratorTerm

end Hilbert16.ScalarSubdivision
