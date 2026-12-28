import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Constant bookkeeping for the fiber truncation error -/

noncomputable section

namespace Hilbert16.AdditiveA

private lemma fiber_succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      calc
        j + 2 ≤ 2 * (j + 1) := by omega
        _ ≤ 2 * 2 ^ (j + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 2) := by simp [pow_succ, Nat.mul_comm]

private lemma fiber_factorial_succ_le (j : ℕ) :
    ((j + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (j + 1) * (j.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast fiber_succ_le_two_pow j
  exact mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)

private lemma fiber_power_factorial_le (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) ^ (j + 1) ≤ Real.exp 1 ^ (j + 1) * ((j + 1).factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp ((j + 1 : ℕ) : ℝ)
    (show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by positivity) (j + 1)
  have hf : 0 < ((j + 1).factorial : ℝ) := by positivity
  have h' := (div_le_iff₀ hf).mp h
  simpa only [Real.exp_one_pow] using h'

private lemma fiber_graph_factorization (K x : ℝ) (j : ℕ) (hx : 0 < x) :
    K ^ (j + 1 + 1) * ((j + 1).factorial : ℝ) * (2 / x) ^ (j + 1) =
      (K * (2 * K) ^ (j + 1) * (((j : ℝ) + 1) / x)) *
        ((j.factorial : ℝ) / x ^ j) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_pow]
  field_simp [hx.ne', pow_succ, mul_pow]
  ring

private lemma fiber_graph_bound (K Q x : ℝ) (j : ℕ)
    (hK : 0 ≤ K) (hQK : 2 * K ≤ Q) (hx : 0 < x)
    (hjx : (j : ℝ) + 1 ≤ x) :
    K ^ (j + 1 + 1) * ((j + 1).factorial : ℝ) * (2 / x) ^ (j + 1) ≤
      (K + 1) * Q ^ (j + 1) * ((j.factorial : ℝ) * x ^ (-(j : ℝ))) := by
  have hQ : 0 ≤ Q := le_trans (mul_nonneg (by norm_num) hK) hQK
  have hpow : (2 * K) ^ (j + 1) ≤ Q ^ (j + 1) := by
    exact pow_le_pow_left₀ (by positivity) hQK _
  have hratio : ((j : ℝ) + 1) / x ≤ 1 := (div_le_one hx).2 hjx
  have hcoef : K * (2 * K) ^ (j + 1) * (((j : ℝ) + 1) / x) ≤
      (K + 1) * Q ^ (j + 1) := by
    calc
      K * (2 * K) ^ (j + 1) * (((j : ℝ) + 1) / x) ≤ K * (2 * K) ^ (j + 1) := by
        have hnonneg : 0 ≤ K * (2 * K) ^ (j + 1) := by positivity
        simpa using mul_le_mul_of_nonneg_left hratio hnonneg
      _ ≤ K * Q ^ (j + 1) := mul_le_mul_of_nonneg_left hpow hK
      _ ≤ (K + 1) * Q ^ (j + 1) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hQ _)
  have hfactor : 0 ≤ (j.factorial : ℝ) / x ^ j :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _)
  have hmul := mul_le_mul_of_nonneg_right hcoef hfactor
  calc
    _ = (K * (2 * K) ^ (j + 1) * (((j : ℝ) + 1) / x)) *
        ((j.factorial : ℝ) / x ^ j) := fiber_graph_factorization K x j hx
    _ ≤ (K + 1) * Q ^ (j + 1) * ((j.factorial : ℝ) / x ^ j) := by
      simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hmul
    _ = (K + 1) * Q ^ (j + 1) * ((j.factorial : ℝ) * x ^ (-(j : ℝ))) := by
      rw [Real.rpow_neg hx.le, Real.rpow_natCast]
      simp [div_eq_mul_inv]

private lemma fiber_residual_factorization (cT x : ℝ) (j : ℕ)
    (hcT : 0 < cT) (hx : 0 < x) :
    x * ((((j + 1 : ℕ) : ℝ) * (2 / x) / cT) ^ (j + 1)) =
      (2 / cT) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ (j + 1) * x ^ (-(j : ℝ)) := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]
  field_simp [hcT.ne', hx.ne', pow_succ]
  simp only [div_pow, mul_pow]
  field_simp [hx.ne', hcT.ne', pow_succ]
  ring

private lemma fiber_residual_bound (Q cT x : ℝ) (j : ℕ)
    (hcT : 0 < cT) (hx : 0 < x)
    (hQe : 4 * Real.exp 1 / cT ≤ Q) :
    x * ((((j + 1 : ℕ) : ℝ) * (2 / x) / cT) ^ (j + 1)) ≤
      Q ^ (j + 1) * ((j.factorial : ℝ) * x ^ (-(j : ℝ))) := by
  let Z : ℝ := (j.factorial : ℝ) * x ^ (-(j : ℝ))
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    positivity
  have hpowfact := fiber_power_factorial_le j
  have hfirst :
      (2 / cT) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ (j + 1) * x ^ (-(j : ℝ)) ≤
        (2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) *
          ((j + 1).factorial : ℝ) * x ^ (-(j : ℝ)) := by
    have hbase : 0 ≤ (2 / cT) ^ (j + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpowfact hbase
    have hmul' := mul_le_mul_of_nonneg_right hmul
      (Real.rpow_nonneg hx.le (-(j : ℝ)))
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
  have hsecond :
      (2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) *
          ((j + 1).factorial : ℝ) * x ^ (-(j : ℝ)) ≤
        (4 * Real.exp 1 / cT) ^ (j + 1) * Z := by
    have hcoef : (2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) * (2 : ℝ) ^ (j + 1) =
        (4 * Real.exp 1 / cT) ^ (j + 1) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp [hcT.ne']
      ring
    have hcoefNonneg : 0 ≤ (2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) *
        x ^ (-(j : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (fiber_factorial_succ_le j) hcoefNonneg
    calc
      _ ≤ (2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) *
          ((2 : ℝ) ^ (j + 1) * (j.factorial : ℝ)) * x ^ (-(j : ℝ)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      _ = (4 * Real.exp 1 / cT) ^ (j + 1) * Z := by
        calc
          _ = ((2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) * (2 : ℝ) ^ (j + 1)) *
              ((j.factorial : ℝ) * x ^ (-(j : ℝ))) := by ring
          _ = _ := by rw [hcoef]
  have hQpow : (4 * Real.exp 1 / cT) ^ (j + 1) ≤ Q ^ (j + 1) := by
    exact pow_le_pow_left₀ (by positivity) hQe _
  have hlast := mul_le_mul_of_nonneg_right hQpow hZ
  calc
    _ = (2 / cT) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ (j + 1) * x ^ (-(j : ℝ)) :=
      fiber_residual_factorization cT x j hcT hx
    _ ≤ (2 / cT) ^ (j + 1) * Real.exp 1 ^ (j + 1) *
        ((j + 1).factorial : ℝ) * x ^ (-(j : ℝ)) := hfirst
    _ ≤ (4 * Real.exp 1 / cT) ^ (j + 1) * Z := hsecond
    _ ≤ Q ^ (j + 1) * Z := by simpa [Z, mul_assoc] using hlast

/- Proof sketch. Put `Z = J! x ^ (-J)`, `Q = 4 (Kg + Ks + Ka + KT + 2 e / cT + 1)`, so
`2 Kg, 2 Ks, Ka, 4 e / cT ≤ Q` and `1 ≤ Q`. Using `(2/x) ^ (J+1) = 2 ^ (J+1) / x ^ (J+1)`,
`(J+1)! = (J+1) J!`, `(J+1)/x ≤ 1` and `x ^ (-J) = (x ^ J)⁻¹`:
`Gg ≤ Kg (2 Kg) ^ (J+1) Z ≤ (Kg + 1) Q ^ (J+1) Z`, similarly `Gs ≤ (Ks + 1) Q ^ (J+1) Z`;
`x Gr = (2/cT) ^ (J+1) (J+1) ^ (J+1) (x ^ J)⁻¹ ≤ (2 e / cT) ^ (J+1) (J+1)! (x^J)⁻¹
≤ (4 e / cT) ^ (J+1) Z ≤ Q ^ (J+1) Z` (`Real.pow_div_factorial_le_exp`, `(J+1)! ≤ 2 ^ (J+1) J!`).
Then `(p/4 x) (2/x) (2 CN Gg + 2 Gs) ≤ (1/4) (2 CN Gg + 2 Gs)` and
`(p/4 x) MT Gr ≤ MT x Gr / 8`; and `E0 ≤ A₀ Ka ^ (J+1) Z ≤ A₀ Q ^ (J+1) Z`. Collect. -/
/-- Bookkeeping of the constants in the optimal truncation error of the fiber
change: the starting term, the graph and slope errors and the residual of order
`J + 1`, integrated along a segment of length `(p/4) x`, are below a fixed
multiple of `Q ^ (J+1) J! x ^ (-J)`. -/
theorem fiber_numeric {Kg Ks Ka KT cT CN MT A₀ Γ p x E0 Gg Gs Gr : ℝ} {J : ℕ}
    (hKg : 0 ≤ Kg) (hKs : 0 ≤ Ks) (hKa : 1 ≤ Ka) (hKT : 0 ≤ KT) (hcT : 0 < cT) (hCN : 0 ≤ CN)
    (hMT : 0 ≤ MT) (hA₀ : 0 ≤ A₀) (hΓ : 0 ≤ Γ) (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hx : 0 < x)
    (hJ : 1 ≤ J) (hJx : (J : ℝ) + 1 ≤ x)
    (hE0 : E0 ≤ A₀ * (Ka ^ (J + 1) * ((J.factorial : ℝ) * x ^ (-(J : ℝ)))))
    (hGg : Gg = Kg ^ (J + 1 + 1) * ((J + 1).factorial : ℝ) * (2 / x) ^ (J + 1))
    (hGs : Gs = Ks ^ (J + 1 + 1) * ((J + 1).factorial : ℝ) * (2 / x) ^ (J + 1))
    (hGr : Gr = (((J + 1 : ℕ) : ℝ) * (2 / x) / cT) ^ (J + 1)) :
    (E0 + (2 / x * (2 * CN * Gg + 2 * Gs) + MT * Gr) * (p / 4 * x - 0)) * Γ ≤
      Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) *
        (4 * (Kg + Ks + Ka + KT + 2 * Real.exp 1 / cT + 1)) ^ (J + 1) *
          ((J.factorial : ℝ) * x ^ (-(J : ℝ))) := by
  let Q : ℝ := 4 * (Kg + Ks + Ka + KT + 2 * Real.exp 1 / cT + 1)
  let Z : ℝ := (J.factorial : ℝ) * x ^ (-(J : ℝ))
  let T : ℝ := Q ^ (J + 1) * Z
  let W : ℝ := 2 * CN * Gg + 2 * Gs
  have hec : 0 ≤ Real.exp 1 / cT := by positivity
  have hQKg : 2 * Kg ≤ Q := by
    dsimp [Q]
    have he : 0 ≤ 2 * Real.exp 1 / cT := by positivity
    nlinarith [hKs, hKa, hKT, he]
  have hQKs : 2 * Ks ≤ Q := by
    dsimp [Q]
    have he : 0 ≤ 2 * Real.exp 1 / cT := by positivity
    nlinarith [hKg, hKa, hKT, he]
  have hQKa : Ka ≤ Q := by
    dsimp [Q]
    have he : 0 ≤ 2 * Real.exp 1 / cT := by positivity
    nlinarith [hKg, hKs, hKT, he]
  have hQe : 4 * Real.exp 1 / cT ≤ Q := by
    dsimp [Q]
    have hrem : 0 ≤ 4 * Kg + 4 * Ks + 4 * Ka + 4 * KT +
        4 * Real.exp 1 / cT + 4 := by positivity
    have hid : 4 * (Kg + Ks + Ka + KT + 2 * Real.exp 1 / cT + 1) =
        4 * Real.exp 1 / cT +
          (4 * Kg + 4 * Ks + 4 * Ka + 4 * KT + 4 * Real.exp 1 / cT + 4) := by ring
    rw [hid]
    exact le_add_of_nonneg_right hrem
  have hQ : 0 ≤ Q := by positivity
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    positivity
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  have hKaPow : Ka ^ (J + 1) ≤ Q ^ (J + 1) := by
    exact pow_le_pow_left₀ (by linarith) hQKa _
  have hE0' : E0 ≤ A₀ * T := by
    calc
      E0 ≤ A₀ * (Ka ^ (J + 1) * Z) := by simpa [Z] using hE0
      _ ≤ A₀ * (Q ^ (J + 1) * Z) := by
        have hmul := mul_le_mul_of_nonneg_right hKaPow hZ
        exact mul_le_mul_of_nonneg_left hmul hA₀
      _ = A₀ * T := by simp [T]
  have hGg0 : 0 ≤ Gg := by rw [hGg]; positivity
  have hGs0 : 0 ≤ Gs := by rw [hGs]; positivity
  have hGg' : Gg ≤ (Kg + 1) * T := by
    rw [hGg]
    have hbound := fiber_graph_bound Kg Q x J hKg hQKg hx hJx
    simpa [T, Z, mul_assoc] using hbound
  have hGs' : Gs ≤ (Ks + 1) * T := by
    rw [hGs]
    have hbound := fiber_graph_bound Ks Q x J hKs hQKs hx hJx
    simpa [T, Z, mul_assoc] using hbound
  have hGr' : x * Gr ≤ T := by
    rw [hGr]
    have hbound := fiber_residual_bound Q cT x J hcT hx hQe
    simpa [T, Z, mul_assoc] using hbound
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hGraphHalf : (1 / 4 : ℝ) * W ≤ CN * Gg + Gs := by
    dsimp [W]
    nlinarith [mul_nonneg hCN hGg0, hGs0]
  have hA : 1 ≤ Kg + 1 := by linarith
  have hB : 1 ≤ Ks + 1 := by linarith
  have hGraphCoefficient : CN * (Kg + 1) + (Ks + 1) ≤
      2 * (CN + 1) * (Kg + 1) * (Ks + 1) := by
    have hprod₁ : 0 ≤ (Kg + 1) * (2 * (Ks + 1) - 1) :=
      mul_nonneg (by linarith [hA]) (by linarith [hB])
    have hprod₂ : 0 ≤ (Ks + 1) * (2 * (Kg + 1) - 1) :=
      mul_nonneg (by linarith [hB]) (by linarith [hA])
    nlinarith [mul_nonneg hCN hprod₁, hprod₂]
  have hGraphTerms : CN * Gg + Gs ≤
      (CN * (Kg + 1) + (Ks + 1)) * T := by
    calc
      CN * Gg + Gs ≤ CN * ((Kg + 1) * T) + (Ks + 1) * T := by
        exact add_le_add (mul_le_mul_of_nonneg_left hGg' hCN) hGs'
      _ = (CN * (Kg + 1) + (Ks + 1)) * T := by ring
  have hGraphBound : (1 / 4 : ℝ) * W ≤
      2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T := by
    calc
      (1 / 4 : ℝ) * W ≤ CN * Gg + Gs := hGraphHalf
      _ ≤ (CN * (Kg + 1) + (Ks + 1)) * T := hGraphTerms
      _ ≤ 2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T := by
        exact mul_le_mul_of_nonneg_right hGraphCoefficient hT
  have hGraphScale : (2 / x) * (p / 4 * x) ≤ (1 / 4 : ℝ) := by
    have hpHalf : p / 2 ≤ (1 / 4 : ℝ) := by linarith [hp]
    calc
      (2 / x) * (p / 4 * x) = p / 2 := by field_simp [hx.ne']; ring
      _ ≤ (1 / 4 : ℝ) := hpHalf
  have hGraphIntegral : (2 / x * W) * (p / 4 * x) ≤
      2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T := by
    calc
      (2 / x * W) * (p / 4 * x) = W * ((2 / x) * (p / 4 * x)) := by ring
      _ ≤ W * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hGraphScale hW0
      _ = (1 / 4 : ℝ) * W := by ring
      _ ≤ 2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T := hGraphBound
  have hp4 : p / 4 ≤ 1 := by linarith [hp]
  have hMTScale : MT * (p / 4) ≤ MT := by
    calc
      MT * (p / 4) ≤ MT * 1 := mul_le_mul_of_nonneg_left hp4 hMT
      _ = MT := by ring
  have hMTNonneg : 0 ≤ MT * (p / 4) := mul_nonneg hMT (by positivity)
  have hResidualIntegral : (MT * Gr) * (p / 4 * x) ≤ MT * T := by
    calc
      (MT * Gr) * (p / 4 * x) = (MT * (p / 4)) * (x * Gr) := by ring
      _ ≤ (MT * (p / 4)) * T := mul_le_mul_of_nonneg_left hGr' hMTNonneg
      _ ≤ MT * T := mul_le_mul_of_nonneg_right hMTScale hT
  have hErrors : (2 / x * W + MT * Gr) * (p / 4 * x) ≤
      2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T + MT * T := by
    calc
      (2 / x * W + MT * Gr) * (p / 4 * x) =
          (2 / x * W) * (p / 4 * x) + (MT * Gr) * (p / 4 * x) := by ring
      _ ≤ 2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T + MT * T :=
        add_le_add hGraphIntegral hResidualIntegral
  have hInner : E0 + (2 / x * W + MT * Gr) * (p / 4 * x) ≤
      (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) * T := by
    calc
      E0 + (2 / x * W + MT * Gr) * (p / 4 * x) ≤
          A₀ * T + (2 * (CN + 1) * (Kg + 1) * (Ks + 1) * T + MT * T) :=
        add_le_add hE0' hErrors
      _ = (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) * T := by ring
  have hScaled := mul_le_mul_of_nonneg_right hInner hΓ
  simpa [T, Z, Q, W, sub_zero, mul_assoc, mul_left_comm, mul_comm] using hScaled

end Hilbert16.AdditiveA
