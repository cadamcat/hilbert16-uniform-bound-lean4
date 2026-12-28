import Mathlib.Analysis.SpecialFunctions.Exp
/-! # Combining the three parts of the far-end comparison -/

noncomputable section

namespace Hilbert16.AdditiveA

/- Proof sketch. Multiply `hdF` by `exp (-ρF) Γ ≥ 0` and bound the three terms.
(1) `δF exp (-ρF) Γ ≤ (r/8) Γ³ exp ρw ≤ (r/8) Γ³ exp (-(21/4) R)` (`Real.exp_add`,
monotonicity of `exp`). (2) `2 (c₁ + c₂) HF exp (-ρF) Γ ≤ 4 u Γ² HF ≤ 4 r Γ² · 22 Cs (r/8) Γ² R
exp (-(21/4) R) = 11 r² Cs Γ⁴ R exp (-(21/4) R)`, using `cᵢ exp (-ρF) ≤ u Γ`.
(3) `(c₁² + c₂²)/(4 r) exp (-ρF) Γ ≤ (2 u² Γ² exp (2 ρF) / (4 r)) exp (-ρF) Γ =
(u² / (2 r)) Γ³ exp ρF ≤ (r/2) Γ³ exp (-(21/4) R)`. Sum, then `Γ³ ≤ Γ⁴ R` and `r/8 + r/2 ≤ r`
(`1 ≤ Γ`, `1 ≤ R`). -/
/-- The far-end comparison of two transported fiber changes, propagated back
to the radial point. -/
theorem neighbor_combine {r u Γ Cs R δF c₁ c₂ HF dF dw ρF ρw : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u)
    (hu : u ≤ r) (hΓ : 1 ≤ Γ) (hCs : 0 ≤ Cs) (hR : 1 ≤ R) (hρF : ρF ≤ -(21 / 4) * R)
    (hρw : ρw ≤ -(21 / 4) * R) (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ ≤ u * Γ * Real.exp ρF)
    (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ ≤ u * Γ * Real.exp ρF)
    (hδ : δF ≤ r / 8 * Γ ^ 2 * Real.exp (ρF + ρw)) (hH0 : 0 ≤ HF)
    (hH : HF ≤ 22 * Cs * (r / 8 * Γ ^ 2 * Real.exp (-(21 / 4) * R)) * R)
    (hdF : dF ≤ δF + 2 * (c₁ + c₂) * HF + (c₁ ^ 2 + c₂ ^ 2) / (4 * r))
    (hdw : dw ≤ dF * Real.exp (-ρF) * Γ) :
    dw ≤ (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
  have hΓ0 : 0 ≤ Γ := le_trans (by norm_num) hΓ
  have hExpCancel : Real.exp ρF * Real.exp (-ρF) = 1 := by
    calc
      Real.exp ρF * Real.exp (-ρF) = Real.exp (ρF + -ρF) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hc₁exp : c₁ * Real.exp (-ρF) ≤ u * Γ := by
    calc
      c₁ * Real.exp (-ρF) ≤ (u * Γ * Real.exp ρF) * Real.exp (-ρF) :=
        mul_le_mul_of_nonneg_right hc₁ (Real.exp_nonneg _)
      _ = u * Γ := by
        calc
          (u * Γ * Real.exp ρF) * Real.exp (-ρF) =
              (u * Γ) * (Real.exp ρF * Real.exp (-ρF)) := by ring
          _ = u * Γ := by rw [hExpCancel, mul_one]
  have hc₂exp : c₂ * Real.exp (-ρF) ≤ u * Γ := by
    calc
      c₂ * Real.exp (-ρF) ≤ (u * Γ * Real.exp ρF) * Real.exp (-ρF) :=
        mul_le_mul_of_nonneg_right hc₂ (Real.exp_nonneg _)
      _ = u * Γ := by
        calc
          (u * Γ * Real.exp ρF) * Real.exp (-ρF) =
              (u * Γ) * (Real.exp ρF * Real.exp (-ρF)) := by ring
          _ = u * Γ := by rw [hExpCancel, mul_one]
  have ha0 : 0 ≤ u * Γ * Real.exp ρF := by positivity
  have hc₁sq : c₁ ^ 2 ≤ (u * Γ * Real.exp ρF) ^ 2 := by
    have hprod : 0 ≤ (u * Γ * Real.exp ρF - c₁) * (u * Γ * Real.exp ρF + c₁) :=
      mul_nonneg (sub_nonneg.mpr hc₁) (add_nonneg ha0 hc₁0)
    nlinarith
  have hc₂sq : c₂ ^ 2 ≤ (u * Γ * Real.exp ρF) ^ 2 := by
    have hprod : 0 ≤ (u * Γ * Real.exp ρF - c₂) * (u * Γ * Real.exp ρF + c₂) :=
      mul_nonneg (sub_nonneg.mpr hc₂) (add_nonneg ha0 hc₂0)
    nlinarith
  have hExpBoundW : Real.exp ρw ≤ Real.exp (-(21 / 4) * R) :=
    Real.exp_le_exp.mpr hρw
  have hExpBoundF : Real.exp ρF ≤ Real.exp (-(21 / 4) * R) :=
    Real.exp_le_exp.mpr hρF
  have hδWeighted : δF * Real.exp (-ρF) * Γ ≤ r / 8 * Γ ^ 3 * Real.exp ρw := by
    calc
      δF * Real.exp (-ρF) * Γ ≤
          (r / 8 * Γ ^ 2 * Real.exp (ρF + ρw)) * Real.exp (-ρF) * Γ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hδ (Real.exp_nonneg _)) hΓ0
      _ = r / 8 * Γ ^ 3 * Real.exp ρw := by
        rw [Real.exp_add]
        calc
          (r / 8 * Γ ^ 2 * (Real.exp ρF * Real.exp ρw)) * Real.exp (-ρF) * Γ =
              (r / 8 * Γ ^ 3 * Real.exp ρw) *
                (Real.exp ρF * Real.exp (-ρF)) := by ring
          _ = r / 8 * Γ ^ 3 * Real.exp ρw := by rw [hExpCancel, mul_one]
  have hδFinal : δF * Real.exp (-ρF) * Γ ≤ r / 8 * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
    have hΓ3 : Γ ^ 3 ≤ Γ ^ 4 * R := by
      calc
        Γ ^ 3 = 1 * Γ ^ 3 := by ring
        _ ≤ Γ * Γ ^ 3 := mul_le_mul_of_nonneg_right hΓ (by positivity)
        _ = Γ ^ 4 := by ring
        _ = Γ ^ 4 * 1 := by ring
        _ ≤ Γ ^ 4 * R := mul_le_mul_of_nonneg_left hR (by positivity)
    calc
      δF * Real.exp (-ρF) * Γ ≤ r / 8 * Γ ^ 3 * Real.exp ρw := hδWeighted
      _ ≤ r / 8 * Γ ^ 3 * Real.exp (-(21 / 4) * R) :=
        mul_le_mul_of_nonneg_left hExpBoundW (by positivity)
      _ = (r / 8 * Real.exp (-(21 / 4) * R)) * Γ ^ 3 := by ring
      _ ≤ (r / 8 * Real.exp (-(21 / 4) * R)) * (Γ ^ 4 * R) :=
        mul_le_mul_of_nonneg_left hΓ3 (by positivity)
      _ = r / 8 * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by ring
  have hmidCore : (c₁ + c₂) * Real.exp (-ρF) ≤ 2 * u * Γ := by
    calc
      (c₁ + c₂) * Real.exp (-ρF) =
          c₁ * Real.exp (-ρF) + c₂ * Real.exp (-ρF) := by ring
      _ ≤ u * Γ + u * Γ := add_le_add hc₁exp hc₂exp
      _ = 2 * u * Γ := by ring
  have hmidSmall : 2 * (c₁ + c₂) * HF * Real.exp (-ρF) * Γ ≤ 4 * u * Γ ^ 2 * HF := by
    calc
      2 * (c₁ + c₂) * HF * Real.exp (-ρF) * Γ =
          2 * ((c₁ + c₂) * Real.exp (-ρF)) * HF * Γ := by ring
      _ ≤ 2 * (2 * u * Γ) * HF * Γ := by
        calc
          2 * ((c₁ + c₂) * Real.exp (-ρF)) * HF * Γ ≤
              2 * ((2 * u * Γ) * HF * Γ) := by
            have hscaled :
                ((c₁ + c₂) * Real.exp (-ρF)) * HF * Γ ≤ (2 * u * Γ) * HF * Γ := by
              calc
                ((c₁ + c₂) * Real.exp (-ρF)) * HF * Γ =
                    (((c₁ + c₂) * Real.exp (-ρF)) * HF) * Γ := by ring
                _ ≤ ((2 * u * Γ) * HF) * Γ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmidCore hH0) hΓ0
                _ = (2 * u * Γ) * HF * Γ := by ring
            calc
              2 * ((c₁ + c₂) * Real.exp (-ρF)) * HF * Γ =
                  2 * (((c₁ + c₂) * Real.exp (-ρF)) * HF * Γ) := by ring
              _ ≤ 2 * ((2 * u * Γ) * HF * Γ) :=
                mul_le_mul_of_nonneg_left hscaled (show 0 ≤ (2 : ℝ) by norm_num)
          _ = 2 * (2 * u * Γ) * HF * Γ := by ring
      _ = 4 * u * Γ ^ 2 * HF := by ring
  have hmidBound : 4 * u * Γ ^ 2 * HF ≤ 11 * r ^ 2 * Cs * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
    calc
      4 * u * Γ ^ 2 * HF ≤ 4 * r * Γ ^ 2 * HF := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
            (by positivity)) hH0
      _ ≤ 4 * r * Γ ^ 2 *
            (22 * Cs * (r / 8 * Γ ^ 2 * Real.exp (-(21 / 4) * R)) * R) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = 11 * r ^ 2 * Cs * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by ring
  have hsumSq : c₁ ^ 2 + c₂ ^ 2 ≤ 2 * (u * Γ * Real.exp ρF) ^ 2 := by
    nlinarith [hc₁sq, hc₂sq]
  have hden : 0 < 4 * r := by positivity
  have hExpSquareCancel : Real.exp ρF * Real.exp ρF * Real.exp (-ρF) = Real.exp ρF := by
    calc
      Real.exp ρF * Real.exp ρF * Real.exp (-ρF) =
          Real.exp ρF * (Real.exp ρF * Real.exp (-ρF)) := by ring
      _ = Real.exp ρF := by rw [hExpCancel, mul_one]
  have hthirdEq :
      (2 * (u * Γ * Real.exp ρF) ^ 2 / (4 * r)) * Real.exp (-ρF) * Γ =
        (u ^ 2 / (2 * r)) * Γ ^ 3 * Real.exp ρF := by
    calc
      (2 * (u * Γ * Real.exp ρF) ^ 2 / (4 * r)) * Real.exp (-ρF) * Γ =
          (2 * u ^ 2 * Γ ^ 2 *
            (Real.exp ρF * Real.exp ρF * Real.exp (-ρF)) / (4 * r)) * Γ := by ring
      _ = (2 * u ^ 2 * Γ ^ 2 * Real.exp ρF / (4 * r)) * Γ := by
        rw [hExpSquareCancel]
      _ = (u ^ 2 * Γ ^ 2 * Real.exp ρF / (2 * r)) * Γ := by
        field_simp [hr.ne'] <;> ring
      _ = (u ^ 2 / (2 * r)) * Γ ^ 3 * Real.exp ρF := by ring
  have huSq : u ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - u)]
  have huDiv : u ^ 2 / (2 * r) ≤ r / 2 := by
    calc
      u ^ 2 / (2 * r) ≤ r ^ 2 / (2 * r) := div_le_div_of_nonneg_right huSq (by positivity)
      _ = r / 2 := by field_simp [hr.ne'] <;> ring
  have hthirdCore :
      (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * Real.exp (-ρF) * Γ ≤
        (u ^ 2 / (2 * r)) * Γ ^ 3 * Real.exp ρF := by
    calc
      (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * Real.exp (-ρF) * Γ ≤
          (2 * (u * Γ * Real.exp ρF) ^ 2 / (4 * r)) * Real.exp (-ρF) * Γ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsumSq hden.le)
            (Real.exp_nonneg _)) hΓ0
      _ = (u ^ 2 / (2 * r)) * Γ ^ 3 * Real.exp ρF := hthirdEq
  have hthirdBound :
      (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * Real.exp (-ρF) * Γ ≤
        r / 2 * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
    calc
      (c₁ ^ 2 + c₂ ^ 2) / (4 * r) * Real.exp (-ρF) * Γ ≤
          (u ^ 2 / (2 * r)) * Γ ^ 3 * Real.exp ρF := hthirdCore
      _ ≤ (r / 2) * Γ ^ 3 * Real.exp ρF :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right huDiv (by positivity)) (Real.exp_nonneg _)
      _ ≤ (r / 2) * Γ ^ 3 * Real.exp (-(21 / 4) * R) :=
        mul_le_mul_of_nonneg_left hExpBoundF (by positivity)
      _ = (r / 2 * Real.exp (-(21 / 4) * R)) * Γ ^ 3 := by ring
      _ ≤ (r / 2 * Real.exp (-(21 / 4) * R)) * (Γ ^ 4 * R) := by
        have hΓ3 : Γ ^ 3 ≤ Γ ^ 4 * R := by
          calc
            Γ ^ 3 = 1 * Γ ^ 3 := by ring
            _ ≤ Γ * Γ ^ 3 := mul_le_mul_of_nonneg_right hΓ (by positivity)
            _ = Γ ^ 4 := by ring
            _ = Γ ^ 4 * 1 := by ring
            _ ≤ Γ ^ 4 * R := mul_le_mul_of_nonneg_left hR (by positivity)
        exact mul_le_mul_of_nonneg_left hΓ3 (by positivity)
      _ = r / 2 * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by ring
  have hbase0 : 0 ≤ Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by positivity
  have hfrac : r / 8 + r / 2 ≤ r := by linarith only [hr]
  have hcoeff : r / 8 + 11 * r ^ 2 * Cs + r / 2 ≤ r + 11 * r ^ 2 * Cs := by
    calc
      r / 8 + 11 * r ^ 2 * Cs + r / 2 = (r / 8 + r / 2) + 11 * r ^ 2 * Cs := by ring
      _ ≤ r + 11 * r ^ 2 * Cs := add_le_add hfrac le_rfl
  have hweighted :
      δF * Real.exp (-ρF) * Γ +
          (2 * (c₁ + c₂) * HF * Real.exp (-ρF) * Γ) +
            ((c₁ ^ 2 + c₂ ^ 2) / (4 * r) * Real.exp (-ρF) * Γ) ≤
        (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by
    calc
      _ ≤ (r / 8 * Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) +
            (11 * r ^ 2 * Cs * Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) +
            (r / 2 * Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) := by
        exact add_le_add (add_le_add hδFinal (hmidSmall.trans hmidBound)) hthirdBound
      _ = (r / 8 + 11 * r ^ 2 * Cs + r / 2) *
            (Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) := by ring
      _ ≤ (r + 11 * r ^ 2 * Cs) * (Γ ^ 4 * R * Real.exp (-(21 / 4) * R)) :=
        mul_le_mul_of_nonneg_right hcoeff hbase0
      _ = (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := by ring
  calc
    dw ≤ dF * Real.exp (-ρF) * Γ := hdw
    _ = dF * (Real.exp (-ρF) * Γ) := by ring
    _ ≤ (δF + 2 * (c₁ + c₂) * HF + (c₁ ^ 2 + c₂ ^ 2) / (4 * r)) *
          (Real.exp (-ρF) * Γ) := mul_le_mul_of_nonneg_right hdF (mul_nonneg (Real.exp_nonneg _) hΓ0)
    _ = δF * Real.exp (-ρF) * Γ +
          (2 * (c₁ + c₂) * HF * Real.exp (-ρF) * Γ) +
            ((c₁ ^ 2 + c₂ ^ 2) / (4 * r) * Real.exp (-ρF) * Γ) := by ring
    _ ≤ (r + 11 * r ^ 2 * Cs) * Γ ^ 4 * R * Real.exp (-(21 / 4) * R) := hweighted

end Hilbert16.AdditiveA
