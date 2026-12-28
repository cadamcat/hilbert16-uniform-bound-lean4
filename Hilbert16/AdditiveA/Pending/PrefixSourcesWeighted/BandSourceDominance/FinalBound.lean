import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# The final comparison in a thin band room

Once the simple cost `U = e^{Rf}` of a cutoff row is at least `exp ((L_r + L_j)/2 - K_D)`, the real
part of a band scale, bounded by `e^{L_l + e}` times its cosine margin `T₁ + T₂` (the own phase
margin of the band and the gap phase), and the logarithmic size `≤ L_j + 1` are both at most a
uniform constant times `e^{-u} U`. Source: `06-additive.tex:1458–1495`; `02-flags.tex:581–727`.
-/

namespace Hilbert16.AdditiveA

/-- If `exp u / M ≤ L` and `M > 0`, then `1 ≤ M · exp (-u) · L`. -/
private theorem one_le_M_exp_neg_mul_of_div_le {u M L : ℝ} (hM : 0 < M)
    (hL : Real.exp u / M ≤ L) : 1 ≤ M * Real.exp (-u) * L := by
  have h1 : Real.exp u ≤ L * M := (div_le_iff₀ hM).mp hL
  have h2 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp (-u) * Real.exp u ≤ Real.exp (-u) * (L * M) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  linarith

/-- If `exp u / M ≤ L` and `M > 0`, then `M / L ≤ M · M · exp (-u)`. -/
private theorem div_le_M_sq_exp_neg_of_div_le {u M L : ℝ} (hM : 0 < M)
    (hL : Real.exp u / M ≤ L) : M / L ≤ M * M * Real.exp (-u) := by
  have hL0 : 0 < L := lt_of_lt_of_le (div_pos (Real.exp_pos u) hM) hL
  rw [div_le_iff₀ hL0]
  have h1 := one_le_M_exp_neg_mul_of_div_le hM hL
  have h2 : M * 1 ≤ M * (M * Real.exp (-u) * L) := mul_le_mul_of_nonneg_left h1 hM.le
  linarith

/-- If `exp u ≤ L`, then `16 / L ≤ 16 · exp (-u)`. -/
private theorem div_le_sixteen_exp_neg_of_exp_le {u L : ℝ} (hL : Real.exp u ≤ L) :
    16 / L ≤ 16 * Real.exp (-u) := by
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos u) hL
  rw [div_le_iff₀ hL0]
  have h1 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (-u) * Real.exp u ≤ Real.exp (-u) * L :=
    mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le
  linarith

/-- The final comparison of a band scale with the simple cost.

Proof sketch. Put `W := exp ((Lr + Lj)/2 - KD) ≤ exp Rf` and `G := Lr - Lj ≥ 0`. Then
`exp (Ll + e) = exp (e + KD) · exp (-(Lj - Ll)) · exp (-(G/2)) · W` (`Real.exp_add`, ring on the
exponents), `exp (e + KD) ≤ exp (KD + 1)`, and `exp (-(Lj - Ll)), exp (-(G/2)) ≤ 1`.
(1) `exp (-(G/2)) T1 ≤ exp (-(G/2)) · 2 (εp + xp) / Λp ≤ 2 (Eb + M Kp) / Λp ≤ 2 (Eb + M Kp) M e^{-u}`
(`Λp ≥ e^u / M > 0`, `exp (-(G/2)) εp ≤ εp ≤ Eb`, `hxp`).
(2) `exp (-(Lj - Ll)) T2 ≤ 11/10 · (M / Λj) · (M Kp) ≤ 11/10 · M³ Kp e^{-u}` (`hy`, `Λj ≥ e^u / M`).
(3) `Bv ≤ Lj + 1 = (Lj + 1) e^{-Lj} e^{Lj} ≤ (16 / Lj) e^{KD} W ≤ 16 e^{-u} e^{KD} W`
(`h16`, `Lj ≥ e^u`, `W ≥ exp (Lj - KD)` as `Lj ≤ Lr`).
Sum the three, use `11/10 M³ Kp ≤ 2 M³ Kp`, `e^{KD} ≤ e^{KD + 1}`, `W ≤ exp Rf`. -/
theorem band_caseB_final {Lr Lj Ll Rf KD e u M Kp Eb εp xp Λp Λj y T1 T2 A Bv : ℝ}
    (hRf : (Lr + Lj) / 2 - KD ≤ Rf) (hG : Lj ≤ Lr) (hLl : Ll ≤ Lj) (he0 : 0 ≤ e)
    (he : e ≤ 1 / 10) (hM : 0 < M) (hKp : 0 ≤ Kp) (hEb : εp ≤ Eb) (hεp : 0 ≤ εp)
    (hT1 : 0 ≤ T1) (hΛpT1 : Λp * T1 ≤ 2 * (εp + xp))
    (hxp : Real.exp (-((Lr - Lj) / 2)) * xp ≤ M * Kp) (hΛp : Real.exp u / M ≤ Λp)
    (hT2 : 0 ≤ T2) (hT2le : T2 ≤ 11 / 10 * (M / Λj) * y) (hy0 : 0 ≤ y)
    (hy : Real.exp (-(Lj - Ll)) * y ≤ M * Kp) (hΛj : Real.exp u / M ≤ Λj)
    (hA : A ≤ Real.exp (Ll + e) * (T1 + T2)) (hB : Bv ≤ Lj + 1)
    (h16 : (Lj + 1) * Real.exp (-Lj) ≤ 16 / Lj) (hLj : Real.exp u ≤ Lj) :
    A + Bv ≤ Real.exp (KD + 1) * (2 * (Eb + M * Kp) * M + 2 * M ^ 3 * Kp + 16) *
      Real.exp (-u) * Real.exp Rf := by
  have hexpu : 0 < Real.exp u := Real.exp_pos u
  have hN : 0 < Real.exp (-u) := Real.exp_pos _
  have hΛp0 : 0 < Λp := lt_of_lt_of_le (div_pos hexpu hM) hΛp
  have hΛj0 : 0 < Λj := lt_of_lt_of_le (div_pos hexpu hM) hΛj
  have hg0 : 0 < Real.exp (-((Lr - Lj) / 2)) := Real.exp_pos _
  have hg1 : Real.exp (-((Lr - Lj) / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha0 : 0 < Real.exp (-(Lj - Ll)) := Real.exp_pos _
  have ha1 : Real.exp (-(Lj - Ll)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hW : 0 < Real.exp ((Lr + Lj) / 2 - KD) := Real.exp_pos _
  have hE : 0 < Real.exp (e + KD) := Real.exp_pos _
  have hK1 : 0 < Real.exp (KD + 1) := Real.exp_pos _
  have hEbK : 0 ≤ Eb + M * Kp := add_nonneg (le_trans hεp hEb) (mul_nonneg hM.le hKp)
  -- exp (Ll + e) = exp (e + KD) · exp (-(Lj - Ll)) · exp (-(G/2)) · W
  have hexpLl : Real.exp (Ll + e) = Real.exp (e + KD) * Real.exp (-(Lj - Ll)) *
      Real.exp (-((Lr - Lj) / 2)) * Real.exp ((Lr + Lj) / 2 - KD) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  -- the T₁ part: exp (-(G/2)) · T₁ ≤ 2 (Eb + M Kp) · M · exp (-u)
  have hgT1 : 0 ≤ Real.exp (-((Lr - Lj) / 2)) * T1 := mul_nonneg hg0.le hT1
  have hC1 : Λp * (Real.exp (-((Lr - Lj) / 2)) * T1) ≤ 2 * (Eb + M * Kp) := by
    have h1 : Real.exp (-((Lr - Lj) / 2)) * (Λp * T1) ≤
        Real.exp (-((Lr - Lj) / 2)) * (2 * (εp + xp)) :=
      mul_le_mul_of_nonneg_left hΛpT1 hg0.le
    have h2 : Real.exp (-((Lr - Lj) / 2)) * εp ≤ Eb := by
      have h3 : Real.exp (-((Lr - Lj) / 2)) * εp ≤ 1 * εp :=
        mul_le_mul_of_nonneg_right hg1 hεp
      linarith
    linarith
  have hP1 : Real.exp (-((Lr - Lj) / 2)) * T1 ≤ 2 * (Eb + M * Kp) * M * Real.exp (-u) := by
    have hinv := one_le_M_exp_neg_mul_of_div_le hM hΛp
    calc Real.exp (-((Lr - Lj) / 2)) * T1
        ≤ Real.exp (-((Lr - Lj) / 2)) * T1 * (M * Real.exp (-u) * Λp) :=
          le_mul_of_one_le_right hgT1 hinv
      _ = M * Real.exp (-u) * (Λp * (Real.exp (-((Lr - Lj) / 2)) * T1)) := by ring
      _ ≤ M * Real.exp (-u) * (2 * (Eb + M * Kp)) :=
          mul_le_mul_of_nonneg_left hC1 (mul_nonneg hM.le hN.le)
      _ = 2 * (Eb + M * Kp) * M * Real.exp (-u) := by ring
  have hX : Real.exp (-(Lj - Ll)) * (Real.exp (-((Lr - Lj) / 2)) * T1) ≤
      2 * (Eb + M * Kp) * M * Real.exp (-u) :=
    le_trans (mul_le_of_le_one_left hgT1 ha1) hP1
  -- the T₂ part: exp (-(Lj - Ll)) · T₂ ≤ 11/10 · M · M · exp (-u) · M · Kp
  have hinvj := div_le_M_sq_exp_neg_of_div_le hM hΛj
  have hT2a : Real.exp (-(Lj - Ll)) * T2 ≤ 11 / 10 * (M * M * Real.exp (-u)) * (M * Kp) := by
    calc Real.exp (-(Lj - Ll)) * T2
        ≤ Real.exp (-(Lj - Ll)) * (11 / 10 * (M / Λj) * y) :=
          mul_le_mul_of_nonneg_left hT2le ha0.le
      _ = 11 / 10 * (M / Λj) * (Real.exp (-(Lj - Ll)) * y) := by ring
      _ ≤ 11 / 10 * (M / Λj) * (M * Kp) :=
          mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) (div_nonneg hM.le hΛj0.le))
      _ ≤ 11 / 10 * (M * M * Real.exp (-u)) * (M * Kp) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinvj (by norm_num))
            (mul_nonneg hM.le hKp)
  have hY : Real.exp (-(Lj - Ll)) * (Real.exp (-((Lr - Lj) / 2)) * T2) ≤
      11 / 10 * (M * M * Real.exp (-u)) * (M * Kp) :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hT2 hg1) ha0.le) hT2a
  -- the band part: Lj + 1 ≤ 16 · exp (-u) · exp KD · W
  have hNLj : Real.exp (-Lj) * Real.exp Lj = 1 := by
    rw [← Real.exp_add]; simp
  have hBv1 : Lj + 1 = (Lj + 1) * Real.exp (-Lj) * Real.exp Lj := by
    rw [mul_assoc, hNLj, mul_one]
  have hexpLj : Real.exp Lj ≤ Real.exp KD * Real.exp ((Lr + Lj) / 2 - KD) := by
    have h1 : Real.exp Lj = Real.exp KD * Real.exp (Lj - KD) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (Lj - KD) ≤ Real.exp ((Lr + Lj) / 2 - KD) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hBv2 : Lj + 1 ≤ 16 * Real.exp (-u) * (Real.exp KD * Real.exp ((Lr + Lj) / 2 - KD)) := by
    have h16' : 16 / Lj ≤ 16 * Real.exp (-u) := div_le_sixteen_exp_neg_of_exp_le hLj
    calc Lj + 1 = (Lj + 1) * Real.exp (-Lj) * Real.exp Lj := hBv1
      _ ≤ 16 / Lj * Real.exp Lj := mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
      _ ≤ 16 * Real.exp (-u) * Real.exp Lj := mul_le_mul_of_nonneg_right h16' (Real.exp_pos _).le
      _ ≤ 16 * Real.exp (-u) * (Real.exp KD * Real.exp ((Lr + Lj) / 2 - KD)) :=
          mul_le_mul_of_nonneg_left hexpLj (by positivity)
  have hKD1 : Real.exp KD ≤ Real.exp (KD + 1) := Real.exp_le_exp.mpr (by linarith)
  have hE1 : Real.exp (e + KD) ≤ Real.exp (KD + 1) := Real.exp_le_exp.mpr (by linarith)
  have hWR : Real.exp ((Lr + Lj) / 2 - KD) ≤ Real.exp Rf := Real.exp_le_exp.mpr hRf
  have hX0 : 0 ≤ 2 * (Eb + M * Kp) * M * Real.exp (-u) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hEbK) hM.le) hN.le
  have hY0 : 0 ≤ 11 / 10 * (M * M * Real.exp (-u)) * (M * Kp) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hM.le hM.le) hN.le))
      (mul_nonneg hM.le hKp)
  -- the A part, with exp (Ll + e) split as above
  have hA3 : A ≤ Real.exp (KD + 1) * Real.exp ((Lr + Lj) / 2 - KD) *
      (2 * (Eb + M * Kp) * M * Real.exp (-u) + 11 / 10 * (M * M * Real.exp (-u)) * (M * Kp)) := by
    have hA2 : A ≤ Real.exp (e + KD) * Real.exp ((Lr + Lj) / 2 - KD) *
        (2 * (Eb + M * Kp) * M * Real.exp (-u) + 11 / 10 * (M * M * Real.exp (-u)) * (M * Kp)) := by
      calc A ≤ Real.exp (Ll + e) * (T1 + T2) := hA
        _ = Real.exp (e + KD) * Real.exp ((Lr + Lj) / 2 - KD) *
            (Real.exp (-(Lj - Ll)) * (Real.exp (-((Lr - Lj) / 2)) * T1) +
              Real.exp (-(Lj - Ll)) * (Real.exp (-((Lr - Lj) / 2)) * T2)) := by
            rw [hexpLl]; ring
        _ ≤ Real.exp (e + KD) * Real.exp ((Lr + Lj) / 2 - KD) *
            (2 * (Eb + M * Kp) * M * Real.exp (-u) + 11 / 10 * (M * M * Real.exp (-u)) * (M * Kp)) :=
            mul_le_mul_of_nonneg_left (add_le_add hX hY) (mul_nonneg hE.le hW.le)
    exact le_trans hA2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hE1 hW.le) (add_nonneg hX0 hY0))
  have hBv4 : Bv ≤ 16 * Real.exp (-u) * (Real.exp (KD + 1) * Real.exp ((Lr + Lj) / 2 - KD)) := by
    have h := le_trans hB hBv2
    have h' : 16 * Real.exp (-u) * (Real.exp KD * Real.exp ((Lr + Lj) / 2 - KD)) ≤
        16 * Real.exp (-u) * (Real.exp (KD + 1) * Real.exp ((Lr + Lj) / 2 - KD)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKD1 hW.le) (by positivity)
    exact le_trans h h'
  -- combine: the constant 11/10 is at most 2, and W ≤ exp Rf
  have hC0 : 0 ≤ 2 * (Eb + M * Kp) * M + 2 * M ^ 3 * Kp + 16 := by
    have h1 : 0 ≤ 2 * (Eb + M * Kp) * M := mul_nonneg (mul_nonneg (by norm_num) hEbK) hM.le
    have h2 : 0 ≤ 2 * M ^ 3 * Kp := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM.le 3)) hKp
    linarith
  have hM3 : 0 ≤ M ^ 3 * Kp := mul_nonneg (pow_nonneg hM.le 3) hKp
  have hCC : 2 * (Eb + M * Kp) * M + 11 / 10 * M ^ 3 * Kp + 16 ≤
      2 * (Eb + M * Kp) * M + 2 * M ^ 3 * Kp + 16 := by
    linarith
  have hQ : 0 ≤ Real.exp (KD + 1) * Real.exp (-u) * Real.exp ((Lr + Lj) / 2 - KD) := by
    positivity
  have hsum : A + Bv ≤ Real.exp (KD + 1) * Real.exp (-u) * Real.exp ((Lr + Lj) / 2 - KD) *
      (2 * (Eb + M * Kp) * M + 11 / 10 * M ^ 3 * Kp + 16) := by
    linarith [hA3, hBv4]
  have hQC : Real.exp (KD + 1) * Real.exp (-u) * Real.exp ((Lr + Lj) / 2 - KD) *
      (2 * (Eb + M * Kp) * M + 11 / 10 * M ^ 3 * Kp + 16) ≤
      Real.exp (KD + 1) * Real.exp (-u) * Real.exp ((Lr + Lj) / 2 - KD) *
      (2 * (Eb + M * Kp) * M + 2 * M ^ 3 * Kp + 16) :=
    mul_le_mul_of_nonneg_left hCC hQ
  have hKNC : 0 ≤ Real.exp (KD + 1) * Real.exp (-u) *
      (2 * (Eb + M * Kp) * M + 2 * M ^ 3 * Kp + 16) :=
    mul_nonneg (mul_nonneg hK1.le hN.le) hC0
  have hfin := mul_le_mul_of_nonneg_left hWR hKNC
  linarith [hsum, hQC, hfin]

end Hilbert16.AdditiveA
