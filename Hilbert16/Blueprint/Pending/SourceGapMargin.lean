import Hilbert16.Blueprint.FlagCalculus.SourceMargins
/-! # A positive common gap for a finite list of exponent differences -/

noncomputable section

namespace Hilbert16.Blueprint

/- Source: 04-calculus.tex:299–304; 03-separation.tex:142–147.
Induct through the finite list after filtering the positive entries.
The fold starts at one; taking min with a positive number preserves positivity,
never increases the result, and bounds it by every retained entry.
-/
/-- The finite margin is positive, at most one, and no larger than any
positive exponent difference on the list.
Source: 04-calculus.tex:299–304; 03-separation.tex:142–147. -/
private theorem foldl_min_pos_spec (xs : List ℝ) :
    ∀ (hxs : ∀ a ∈ xs, 0 < a) (b : ℝ), 0 < b →
      0 < xs.foldl min b ∧ xs.foldl min b ≤ b ∧
        ∀ a ∈ xs, xs.foldl min b ≤ a := by
  induction xs with
  | nil =>
      intro hxs b hb
      simp [hb]
  | cons a xs ih =>
      intro hxs b hb
      have ha : 0 < a := hxs a (by simp)
      have htail : ∀ c ∈ xs, 0 < c := by
        intro c hc
        exact hxs c (by simp [hc])
      have hrec := ih htail (min b a) (lt_min hb ha)
      simp only [List.foldl_cons]
      rcases hrec with ⟨hp, hlemin, hbound⟩
      refine ⟨hp, ?_, ?_⟩
      · exact le_trans hlemin (min_le_left _ _)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_trans hlemin (min_le_right _ _)
        · exact hbound c hc

theorem positiveSourceGapMargin_spec (gaps : List ℝ) :
    0 < positiveSourceGapMargin gaps ∧ positiveSourceGapMargin gaps ≤ 1 ∧
      ∀ a ∈ gaps, 0 < a → positiveSourceGapMargin gaps ≤ a := by
  unfold positiveSourceGapMargin
  have hpos : ∀ a ∈ gaps.filter (fun a => decide (0 < a)), 0 < a := by
    intro a ha
    simp only [List.mem_filter] at ha
    exact of_decide_eq_true ha.2
  have hs := foldl_min_pos_spec (gaps.filter (fun a => decide (0 < a))) hpos 1 (by norm_num)
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro a ha hapos
  apply hs.2.2 a
  simp only [List.mem_filter]
  exact ⟨ha, by simp [hapos]⟩

end Hilbert16.Blueprint
