import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
/-!
# A uniform lower bound for the current scale below the side

At heights at or below its side, a band's own scale dominates
`scale_j / (constant · log^{sidePower+1} scale_j)`, and the function
`e^f / f^5` is at least `e^5 / 5^5` for `f ≥ 1`. So below the side the current
scale is bounded below by `e^5 / (5^5 · constant)`, uniformly over a
controlled family. Bounded additive constants of derived growth estimates are
absorbed by this bound.
Source: 02-flags.tex:581–727; 03-separation.tex:115–118,149–153.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

/-- `y ≤ e^{y - 1}`. -/
private theorem le_exp_sub_one (y : ℝ) : y ≤ Real.exp (y - 1) := by
  have := Real.add_one_le_exp (y - 1)
  linarith

/-- `e^5 / 5^5 ≤ e^f / f^5` for `0 < f`. -/
theorem exp_div_pow_five_lower {f : ℝ} (hf : 0 < f) :
    Real.exp 5 / 5 ^ 5 ≤ Real.exp f / f ^ 5 := by
  have hy : f / 5 ≤ Real.exp (f / 5 - 1) := le_exp_sub_one _
  have hy0 : 0 ≤ f / 5 := by positivity
  have hpow : (f / 5) ^ 5 ≤ Real.exp (f / 5 - 1) ^ 5 := pow_le_pow_left₀ hy0 hy 5
  have hexp : Real.exp (f / 5 - 1) ^ 5 = Real.exp (f - 5) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp] at hpow
  have hf5 : 0 < f ^ 5 := by positivity
  rw [div_le_div_iff₀ (by positivity) hf5]
  have h1 : f ^ 5 = 5 ^ 5 * (f / 5) ^ 5 := by ring
  have h2 : Real.exp f = Real.exp 5 * Real.exp (f - 5) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h1, h2]
  have he5 : 0 < Real.exp 5 := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left hpow (le_of_lt (mul_pos he5 (by norm_num : (0 : ℝ) < 5 ^ 5)))]

/-- Below its side, a band's current scale has real part at least
`e^5 / (5^5 · constant)`. -/
theorem belowSide_scale_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).belowSide) :
    Real.exp 5 / (5 ^ 5 * G.constant) ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc := G.constant_positive
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hscale : P.scale j z.re = Real.exp f := rfl
  calc Real.exp 5 / (5 ^ 5 * G.constant)
      = (Real.exp 5 / 5 ^ 5) / G.constant := by field_simp
    _ ≤ (Real.exp f / f ^ 5) / G.constant :=
        div_le_div_of_nonneg_right (exp_div_pow_five_lower hf0) hc.le
    _ ≤ Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) := by
        rw [div_div, mul_comm (f ^ 5)]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc hrpow_pos)
          (mul_le_mul_of_nonneg_left hrpow hc.le)
    _ ≤ ((G.determination sign j).scale j z).re := by rw [← hscale]; exact hmain

#print axioms belowSide_scale_lower

/-- Below its side and past `log scale_j ≥ 720 c + 1` with `constant ≤ c`, a band's
current scale has real part at least one. -/
theorem one_le_belowSide_scale {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).belowSide) {c : ℝ} (hc : G.constant ≤ c)
    (hf : 720 * c + 1 ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hexp : f ^ 6 / 720 ≤ Real.exp f := by
    have := Real.pow_div_factorial_le_exp (x := f) hf0.le 6
    simpa [Nat.factorial] using this
  have hbig : G.constant * f ^ 5 ≤ Real.exp f := by
    have h1 : G.constant * f ^ 5 ≤ c * f ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : c * f ^ 5 ≤ f ^ 6 / 720 := by
      have hf5 : 0 ≤ f ^ 5 := by positivity
      have : 720 * c ≤ f := by linarith
      calc c * f ^ 5 = (720 * c) * f ^ 5 / 720 := by ring
        _ ≤ f * f ^ 5 / 720 := by gcongr
        _ = f ^ 6 / 720 := by ring
    linarith
  have hden : 0 < G.constant * Real.rpow f (G.sidePower + 1) := mul_pos hc0 hrpow_pos
  have hscale : P.scale j z.re = Real.exp f := rfl
  calc (1 : ℝ) ≤ P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) := by
        rw [le_div_iff₀ hden, one_mul, hscale]
        exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans hbig
    _ ≤ _ := hmain

#print axioms one_le_belowSide_scale

end Hilbert16.PacketCalculus
