import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Filter
open scoped Topology

/-- Finite positive tail bound plus a finite head gives one positive lower bound. -/
private theorem exists_pos_le_forall (f : ℕ → ℝ) (hf : ∀ a, 0 < f a) :
    ∀ (N : ℕ) (c₀ : ℝ), 0 < c₀ → (∀ a, N ≤ a → c₀ ≤ f a) →
      ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ f a
  | 0, c₀, hc₀, hN => ⟨c₀, hc₀, fun a => hN a (Nat.zero_le a)⟩
  | N + 1, c₀, hc₀, hN =>
    exists_pos_le_forall f hf N (min c₀ (f N)) (lt_min hc₀ (hf N)) fun a ha => by
      rcases eq_or_lt_of_le ha with heq | hlt
      · rw [← heq]
        exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hN a (Nat.succ_le_of_lt hlt))

/- Bound the receding anchor sequence below by handling its finite prefix.
Take the maximum of zero, backstep+2, the real-part and log-eight bounds,
and backstep+log(32/c). The reached height is then at least one and the
old anchor plus two. Split exp(u) at that anchor and combine the supplied
scaled width with exp(u-anchor)>=32/c to obtain the width comparison;
exp(u)>=8 gives the one-half comparison. All divisions are real. -/
/-- An exponentially scaled width floor lets one common anchor shift place
all later heights inside a fixed fraction of the original member strips.
Source: 02-flags.tex:288–295,581–634; 03-separation.tex:91–112;
04-calculus.tex:46–77. -/
theorem relativeStrip_after_common_shift
    (anchor width : ℕ → ℝ)
    (anchors_far : Tendsto anchor atTop atTop)
    (c : ℝ) (hc : 0 < c)
    (scaled_width : ∀ a, c ≤ width a * Real.exp (anchor a))
    (backstep : ℝ) :
    ∃ minShift : ℝ, 0 ≤ minShift ∧
      ∀ shift : ℝ, minShift ≤ shift → ∀ (a : ℕ) (u : ℝ),
        anchor a + shift - backstep ≤ u →
          1 ≤ u ∧ anchor a + 2 ≤ u ∧
            4 / Real.exp u ≤ min (1 / 2) (width a / 8) := by
  have hexp_ev : ∀ᶠ a in atTop, (1 : ℝ) ≤ Real.exp (anchor a) :=
    (Real.tendsto_exp_atTop.comp anchors_far).eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hexp_ev
  obtain ⟨cExp, hcExp, hcExp_le⟩ :=
    exists_pos_le_forall (fun a => Real.exp (anchor a)) (fun _ => Real.exp_pos _) N 1 one_pos hN
  let A_min : ℝ := Real.log cExp
  have hA : ∀ a, A_min ≤ anchor a := by
    intro a
    rw [← Real.log_exp (anchor a)]
    exact (Real.log_le_log_iff hcExp (Real.exp_pos _)).2 (hcExp_le a)
  have h8pos : (0 : ℝ) < 8 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h32pos : 0 < (32 : ℝ) / c := div_pos (by norm_num) hc
  let minShift : ℝ :=
    max 0 <|
      max (backstep + 2) <|
        max (backstep + 1 - A_min) <|
          max (backstep + Real.log 8 - A_min) (backstep + Real.log ((32 : ℝ) / c))
  refine ⟨minShift, le_max_left _ _, ?_⟩
  intro shift hshift a u hu
  have hA := hA a
  have hshift2 : backstep + 2 ≤ shift :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hshift
  have hshift1 : backstep + 1 - A_min ≤ shift :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hshift
  have hshift8 : backstep + Real.log 8 - A_min ≤ shift :=
    le_trans
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _))
      hshift
  have hshift32 : backstep + Real.log ((32 : ℝ) / c) ≤ shift :=
    le_trans
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _))
      hshift
  have h_anchor2 : anchor a + 2 ≤ u := by
    have : anchor a + 2 ≤ anchor a + shift - backstep := by linarith
    exact le_trans this hu
  have h_one : (1 : ℝ) ≤ u := by
    have : (1 : ℝ) ≤ anchor a + shift - backstep := by linarith
    exact le_trans this hu
  have h_log8 : Real.log 8 ≤ u := by
    have : Real.log 8 ≤ anchor a + shift - backstep := by linarith
    exact le_trans this hu
  have hexp8 : (8 : ℝ) ≤ Real.exp u := by
    have hlog : Real.exp (Real.log 8) ≤ Real.exp u := Real.exp_le_exp.2 h_log8
    rwa [Real.exp_log h8pos] at hlog
  have hhalf : 4 / Real.exp u ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos u)]
    have : (4 : ℝ) ≤ (1 / 2) * Real.exp u := by linarith
    exact this
  have hgap : Real.log ((32 : ℝ) / c) ≤ u - anchor a := by
    have : anchor a + Real.log ((32 : ℝ) / c) ≤ anchor a + shift - backstep := by linarith
    linarith
  have hexp_gap : (32 : ℝ) / c ≤ Real.exp (u - anchor a) :=
    (Real.log_le_iff_le_exp h32pos).1 hgap
  have hwpos : 0 < width a :=
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le hc (scaled_width a))
  have h32eq : c * ((32 : ℝ) / c) = 32 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (32 : ℝ) (ne_of_gt hc)
  have hexp_split : Real.exp u = Real.exp (anchor a) * Real.exp (u - anchor a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : (32 : ℝ) ≤ width a * Real.exp u := by
    calc
      (32 : ℝ) = c * ((32 : ℝ) / c) := h32eq.symm
      _ ≤ (width a * Real.exp (anchor a)) * Real.exp (u - anchor a) :=
        mul_le_mul (scaled_width a) hexp_gap (le_of_lt h32pos)
          (mul_pos hwpos (Real.exp_pos _)).le
      _ = width a * (Real.exp (anchor a) * Real.exp (u - anchor a)) := by ring
      _ = width a * Real.exp u := by rw [← hexp_split]
  have hwidth : 4 / Real.exp u ≤ width a / 8 := by
    rw [div_le_div_iff₀ (Real.exp_pos u) h8pos]
    have h48 : (4 : ℝ) * 8 = 32 := by norm_num
    exact h48.symm ▸ hprod
  exact ⟨h_one, h_anchor2, le_min hhalf hwidth⟩

end Hilbert16.OrdinaryPacketPackages
