import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeLifted
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The fringe term against the infinite-anchor profile term in a lifted logarithm -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- A geometric tail: if `G * (L + m) * r ≤ 1/2`, the terms `G^(j+1) j! r^j` for
`j = L, …, L + m - 1` sum to at most twice the term at `j = L`. -/
private lemma lifted_geom_tail (G r : ℝ) (hG : 0 ≤ G) (hr : 0 ≤ r) (L m : ℕ)
    (hJ : G * ((L + m : ℕ) : ℝ) * r ≤ 1 / 2) :
    ∑ k ∈ Finset.range m, G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k) ≤
      2 * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L) := by
  have hc : 0 ≤ G ^ (L + 1) * (L.factorial : ℝ) * r ^ L :=
    mul_nonneg (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)) (pow_nonneg hr _)
  have key : ∀ k, k ≤ m → G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k) ≤
      (1 / 2) ^ k * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have h1 : ((L + k + 1 : ℕ) : ℝ) ≤ ((L + m : ℕ) : ℝ) := by
        exact_mod_cast (show L + k + 1 ≤ L + m by omega)
      have hstep : G * ((L + k + 1 : ℕ) : ℝ) * r ≤ 1 / 2 :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hG) hr) hJ
      have hT : 0 ≤ G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k) :=
        mul_nonneg (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)) (pow_nonneg hr _)
      have hterm : G ^ (L + (k + 1) + 1) * ((L + (k + 1)).factorial : ℝ) * r ^ (L + (k + 1)) =
          (G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k)) *
            (G * ((L + k + 1 : ℕ) : ℝ) * r) := by
        rw [show L + (k + 1) = (L + k) + 1 from by omega, Nat.factorial_succ]
        push_cast
        ring
      calc G ^ (L + (k + 1) + 1) * ((L + (k + 1)).factorial : ℝ) * r ^ (L + (k + 1))
          = (G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k)) *
            (G * ((L + k + 1 : ℕ) : ℝ) * r) := hterm
        _ ≤ (G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hstep hT
        _ ≤ ((1 / 2) ^ k * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L)) * (1 / 2) :=
            mul_le_mul_of_nonneg_right ih' (by norm_num)
        _ = (1 / 2) ^ (k + 1) * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L) := by ring
  calc ∑ k ∈ Finset.range m, G ^ (L + k + 1) * ((L + k).factorial : ℝ) * r ^ (L + k)
      ≤ ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L) :=
        Finset.sum_le_sum fun k hk => key k (le_of_lt (Finset.mem_range.1 hk))
    _ = (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (G ^ (L + 1) * (L.factorial : ℝ) * r ^ L) :=
        mul_le_mul_of_nonneg_right (sum_geometric_two_le m) hc

/-- Splitting the expansion at order `L`: the terms of order below `L` are compared with the
profile terms, the terms of order `L ≤ j < L + m` are bounded by the geometric tail. -/
private lemma lifted_core_bound (F P : ℕ → ℂ) (e : ℂ) (G Gi Ci Mx : ℝ) (L m : ℕ)
    (hG : 0 ≤ G) (hGi : 0 ≤ Gi) (hCi : 0 ≤ Ci) (hMx : 0 ≤ Mx) (he : ‖e‖ ≤ 1)
    (hF : ∀ j, ‖F j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (hD : ∀ j, ‖F j - P j‖ ≤ Ci * Gi ^ (j + 1) * (j.factorial : ℝ) * Mx)
    (hJ : G * ((L + m : ℕ) : ℝ) * ‖e‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.range (L + m), F j * e ^ j - ∑ j ∈ Finset.range L, P j * e ^ j‖ ≤
      (∑ j ∈ Finset.range L, Ci * Gi ^ (j + 1) * (j.factorial : ℝ) * Mx) +
        2 * (G ^ (L + 1) * (L.factorial : ℝ) * ‖e‖ ^ L) := by
  have hsplit : ∑ j ∈ Finset.range (L + m), F j * e ^ j - ∑ j ∈ Finset.range L, P j * e ^ j =
      ∑ j ∈ Finset.range L, (F j - P j) * e ^ j +
        ∑ k ∈ Finset.range m, F (L + k) * e ^ (L + k) := by
    rw [Finset.sum_range_add]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 : ‖∑ j ∈ Finset.range L, (F j - P j) * e ^ j‖ ≤
      ∑ j ∈ Finset.range L, Ci * Gi ^ (j + 1) * (j.factorial : ℝ) * Mx := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    have hej : ‖e‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) he
    have hnn : 0 ≤ Ci * Gi ^ (j + 1) * (j.factorial : ℝ) * Mx :=
      mul_nonneg (mul_nonneg (mul_nonneg hCi (pow_nonneg hGi _)) (Nat.cast_nonneg _)) hMx
    calc ‖F j - P j‖ * ‖e‖ ^ j ≤ (Ci * Gi ^ (j + 1) * (j.factorial : ℝ) * Mx) * 1 :=
          mul_le_mul (hD j) hej (pow_nonneg (norm_nonneg _) _) hnn
      _ = Ci * Gi ^ (j + 1) * (j.factorial : ℝ) * Mx := mul_one _
  have h2 : ‖∑ k ∈ Finset.range m, F (L + k) * e ^ (L + k)‖ ≤
      ∑ k ∈ Finset.range m, G ^ (L + k + 1) * ((L + k).factorial : ℝ) * ‖e‖ ^ (L + k) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hF (L + k)) (pow_nonneg (norm_nonneg _) _)
  have h3 := lifted_geom_tail G ‖e‖ hG (norm_nonneg e) L m hJ
  have h4 := norm_add_le (∑ j ∈ Finset.range L, (F j - P j) * e ^ j)
    (∑ k ∈ Finset.range m, F (L + k) * e ^ (L + k))
  linarith

/-- The norm of the complex power `q ^ (j/d)` at a point with `1 ≤ ‖q‖ ≤ B`. -/
private lemma lifted_chargePower_norm (d : ℕ) (hd : 1 ≤ d) (B : ℝ) (j : ℤ) (q : ℂ)
    (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B) :
    ‖chargePower d j q‖ ≤ Real.exp (|(j : ℝ)| * (|Real.log B| + Real.pi)) := by
  have hqpos : 0 < ‖q‖ := by linarith
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq1
    linarith
  have hlog0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq1
  have hlogB : Real.log ‖q‖ ≤ Real.log B := Real.log_le_log hqpos hqB
  have hCq : Real.log ‖q‖ ≤ |Real.log B| + Real.pi :=
    le_trans (hlogB.trans (le_abs_self _)) (le_add_of_nonneg_right Real.pi_pos.le)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hjd : |(j : ℝ) / d| ≤ |(j : ℝ)| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < d)]
    exact div_le_self (abs_nonneg _) hd'
  unfold chargePower
  rw [Complex.norm_cpow_of_ne_zero hq0]
  have hre : ((j : ℂ) / (d : ℂ)).re = (j : ℝ) / d := by simp
  have him : ((j : ℂ) / (d : ℂ)).im = 0 := by simp
  rw [hre, him, mul_zero, Real.exp_zero, div_one, Real.rpow_def_of_pos hqpos]
  apply Real.exp_le_exp.2
  calc Real.log ‖q‖ * ((j : ℝ) / d) ≤ |Real.log ‖q‖ * ((j : ℝ) / d)| := le_abs_self _
    _ = Real.log ‖q‖ * |(j : ℝ) / d| := by rw [abs_mul, abs_of_nonneg hlog0]
    _ ≤ (|Real.log B| + Real.pi) * |(j : ℝ)| :=
        mul_le_mul hCq hjd (abs_nonneg _) (by positivity)
    _ = |(j : ℝ)| * (|Real.log B| + Real.pi) := mul_comm _ _

/-- A bound on the complex logarithm of `q` with `1 ≤ ‖q‖ ≤ B`. -/
private lemma lifted_log_norm_le (B : ℝ) (q : ℂ) (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B) :
    ‖Complex.log q‖ ≤ |Real.log B| + Real.pi := by
  have hqpos : 0 < ‖q‖ := by linarith
  have hlog0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq1
  have hlogB : Real.log ‖q‖ ≤ Real.log B := Real.log_le_log hqpos hqB
  have h1 : |Real.log ‖q‖| ≤ |Real.log B| := by
    rw [abs_of_nonneg hlog0]
    exact hlogB.trans (le_abs_self _)
  have h2 : |Complex.arg q| ≤ Real.pi := Complex.abs_arg_le_pi q
  calc ‖Complex.log q‖ ≤ |(Complex.log q).re| + |(Complex.log q).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖q‖| + |Complex.arg q| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ |Real.log B| + Real.pi := add_le_add h1 h2

/-- The norm of one lifted prefactor `q^{α/d} e^{βΛ/d} (log q)^e Λ^f`. -/
private lemma lifted_prefactor_norm (d : ℕ) (hd : 1 ≤ d) (B : ℝ) (p : ℤ × ℤ × ℕ × ℕ)
    (q Λ : ℂ) (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B) :
    ‖chargeLiftedPrefactor d p q Λ‖ ≤
      Real.exp (|(p.1 : ℝ)| * (|Real.log B| + Real.pi)) *
        Real.exp ((p.2.1 : ℝ) * Λ.re / d) *
        (|Real.log B| + Real.pi) ^ p.2.2.1 * (1 + ‖Λ‖) ^ p.2.2.2 := by
  unfold chargeLiftedPrefactor
  have hexp : ‖Complex.exp ((p.2.1 : ℂ) * Λ / (d : ℂ))‖ =
      Real.exp ((p.2.1 : ℝ) * Λ.re / d) := by
    rw [Complex.norm_exp, Complex.div_natCast_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero]
  have hA := lifted_chargePower_norm d hd B p.1 q hq1 hqB
  have hL := lifted_log_norm_le B q hq1 hqB
  have hΛ : ‖Λ‖ ≤ 1 + ‖Λ‖ := by linarith [norm_nonneg Λ]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hexp]
  exact mul_le_mul (mul_le_mul (mul_le_mul hA le_rfl (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hΛ _) (by positivity) (by positivity)

/-- The modulus of `ζ 0 = exp((log q - Λ)/d)`. -/
private lemma lifted_zeta0_norm (d : ℕ) (q Λ : ℂ) :
    ‖Complex.exp ((Complex.log q - Λ) / d)‖ =
      Real.exp (Real.log ‖q‖ / d) * Real.exp (-Λ.re / d) := by
  rw [Complex.norm_exp, Complex.div_natCast_re, Complex.sub_re, Complex.log_re,
    ← Real.exp_add]
  congr 1
  ring

/-- The `d`-th power of the modulus of `ζ 0` is `‖q‖ e^{-Re Λ}`. -/
private lemma lifted_zeta0_pow (d : ℕ) (hd : 1 ≤ d) (q Λ : ℂ) (hq1 : 1 ≤ ‖q‖) :
    ‖Complex.exp ((Complex.log q - Λ) / d)‖ ^ d = ‖q‖ * Real.exp (-Λ.re) := by
  have hqpos : 0 < ‖q‖ := by linarith
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [lifted_zeta0_norm d q Λ, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    show (d : ℝ) * (Real.log ‖q‖ / d) = Real.log ‖q‖ from by field_simp,
    show (d : ℝ) * (-Λ.re / d) = -Λ.re from by field_simp, Real.exp_log hqpos]

/-- The modulus of `ζ 2 = exp(-Λ/d) Λ`. -/
private lemma lifted_zeta2_norm (d : ℕ) (Λ : ℂ) :
    ‖Complex.exp (-Λ / d) * Λ‖ = Real.exp (-Λ.re / d) * ‖Λ‖ := by
  rw [norm_mul, Complex.norm_exp, Complex.div_natCast_re, Complex.neg_re]

/-- The key exponential comparison: `e^{βy} e^{-Py} ≤ e^{-fy}` when `β + f ≤ P` and `y ≥ 0`. -/
private lemma lifted_key_exp (β : ℝ) (f P : ℕ) (hβ : β + (f : ℝ) ≤ (P : ℝ)) (y : ℝ)
    (hy : 0 ≤ y) :
    Real.exp (β * y) * Real.exp (-y) ^ P ≤ Real.exp (-y) ^ f := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) hy]

/-- Two exponential comparisons used for the two parts of the profile estimate. -/
private lemma lifted_exp_bounds (β : ℝ) (f M P : ℕ) (hβ : β + (f : ℝ) ≤ (P : ℝ))
    (y x s E : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hs : 1 ≤ s)
    (hE : Real.exp (-y) * s ≤ E) :
    Real.exp (β * y) * s ^ f * (Real.exp (-y) * s) ^ (M + P) ≤
        E ^ f * ((Real.exp (-y) * s) ^ M * s ^ P) ∧
      Real.exp (β * y) * s ^ f * Real.exp (-x) ^ (M + P) ≤
        E ^ f * ((Real.exp (-y) * s) ^ M * s ^ P) := by
  have hu0 : 0 < Real.exp (-y) := Real.exp_pos _
  have hs0 : 0 < s := by linarith
  have hkey := lifted_key_exp β f P hβ y hy
  have hεE : (Real.exp (-y) * s) ^ f ≤ E ^ f :=
    pow_le_pow_left₀ (mul_nonneg hu0.le hs0.le) hE f
  have hE0 : 0 ≤ E := le_trans (mul_nonneg hu0.le hs0.le) hE
  have hsMP : 1 ≤ s ^ M * s ^ P := by
    have h1 : 1 ≤ s ^ M := one_le_pow₀ hs
    have h2 : 1 ≤ s ^ P := one_le_pow₀ hs
    nlinarith
  have hA : Real.exp (-y) ^ M ≤ (Real.exp (-y) * s) ^ M * s ^ P := by
    rw [mul_pow]
    calc Real.exp (-y) ^ M = Real.exp (-y) ^ M * 1 := (mul_one _).symm
      _ ≤ Real.exp (-y) ^ M * (s ^ M * s ^ P) :=
          mul_le_mul_of_nonneg_left hsMP (pow_nonneg hu0.le _)
      _ = Real.exp (-y) ^ M * s ^ M * s ^ P := by ring
  constructor
  · have e1 : Real.exp (β * y) * s ^ f * (Real.exp (-y) * s) ^ (M + P) =
        (Real.exp (-y) ^ M * s ^ M * s ^ P) *
          (Real.exp (β * y) * Real.exp (-y) ^ P * s ^ f) := by
      rw [mul_pow, pow_add]
      ring
    have hbound : Real.exp (β * y) * Real.exp (-y) ^ P * s ^ f ≤ E ^ f := by
      calc Real.exp (β * y) * Real.exp (-y) ^ P * s ^ f ≤ Real.exp (-y) ^ f * s ^ f :=
            mul_le_mul_of_nonneg_right hkey (pow_nonneg hs0.le _)
        _ = (Real.exp (-y) * s) ^ f := by rw [mul_pow]
        _ ≤ E ^ f := hεE
    have hpos : 0 ≤ Real.exp (-y) ^ M * s ^ M * s ^ P :=
      mul_nonneg (mul_nonneg (pow_nonneg hu0.le _) (pow_nonneg hs0.le _)) (pow_nonneg hs0.le _)
    rw [e1]
    calc (Real.exp (-y) ^ M * s ^ M * s ^ P) * (Real.exp (β * y) * Real.exp (-y) ^ P * s ^ f)
        ≤ (Real.exp (-y) ^ M * s ^ M * s ^ P) * E ^ f :=
          mul_le_mul_of_nonneg_left hbound hpos
      _ = E ^ f * (Real.exp (-y) ^ M * s ^ M * s ^ P) := by ring
      _ = E ^ f * ((Real.exp (-y) * s) ^ M * s ^ P) := by rw [mul_pow]
  · have hxy : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
    have hx' : Real.exp (-x) ^ (M + P) ≤ Real.exp (-y) ^ (M + P) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hxy _
    calc Real.exp (β * y) * s ^ f * Real.exp (-x) ^ (M + P)
        ≤ Real.exp (β * y) * s ^ f * Real.exp (-y) ^ (M + P) :=
          mul_le_mul_of_nonneg_left hx'
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0.le _))
      _ = Real.exp (-y) ^ M * s ^ f * (Real.exp (β * y) * Real.exp (-y) ^ P) := by
          rw [pow_add]
          ring
      _ ≤ Real.exp (-y) ^ M * s ^ f * Real.exp (-y) ^ f :=
          mul_le_mul_of_nonneg_left hkey
            (mul_nonneg (pow_nonneg hu0.le _) (pow_nonneg hs0.le _))
      _ = Real.exp (-y) ^ M * (Real.exp (-y) * s) ^ f := by
          rw [mul_pow]
          ring
      _ ≤ Real.exp (-y) ^ M * E ^ f :=
          mul_le_mul_of_nonneg_left hεE (pow_nonneg hu0.le _)
      _ = E ^ f * Real.exp (-y) ^ M := mul_comm _ _
      _ ≤ E ^ f * ((Real.exp (-y) * s) ^ M * s ^ P) :=
          mul_le_mul_of_nonneg_left hA (pow_nonneg hE0 _)

/- Proof sketch. Write `d := X.denominator`, `ζ := chargeLiftedArguments d q Λ`, `σ := Real.exp (-Λ.re / d)`
(`‖e^{-Λ/d}‖ = σ`, `‖e^{-Λ}‖ = σ^d`) and `ε := σ (1 + ‖Λ‖)`. Take `P` with `β + f ≤ P` for every prefactor
`(α, β, e, f)` of `X.prefactors word upper n` (`P := sup (β + f).toNat`). Fix `B`, `M`, `proportion`
and put `L := M + P`.
Facts at the lifted point (all for `Λ.re > T` with `T` large in terms of `B`, `L`, `proportion`):
`‖q‖ ≤ B`, `1 < ‖q‖`, `‖log q‖ ≤ log (max 1 B) + π`; `‖ζ 0‖ = ‖q‖^{1/d} σ`, so `‖ζ 0‖ ^ d * R ≤ 4 ‖q‖ < 64 ‖q‖`
(`R ≤ 4 e^{Λ.re}`); `‖q‖ < R` (`R ≥ e^{Λ.re} / 4 > B`); `‖ζ 1‖ ≤ C_B ε`; `ε ≤ σ + ‖ζ 2‖ ≤ 1 + X.radius / 2 =: E`
(`‖ζ 2‖ = σ ‖Λ‖`, hypothesis `hζ`); `J ≥ L` (`2 J ≥ proportion e^{Λ.re}`). Prefactor:
`‖chargeLiftedPrefactor d π q Λ‖ ≤ C_B e^{β Λ.re / d} (1 + ‖Λ‖)^f`.
(1) Profile part, `j < L`: `X.infinite_anchor word upper n π` at order `L` (its `G, C_L`), at
`(R, q, ζ, w)`: `‖fringe … j R q ζ w - chargeProfileSum L (infinite … j) q ζ w‖ ≤
C_L G^{j+1} j! (max ‖ζ 0‖ ‖ζ 1‖ ^ L + R⁻¹ ^ L) ≤ C (ε^L + σ^{dL})` and `σ^{dL} ≤ σ^L ≤ ε^L`. Times the prefactor
and `σ^{dj} ≤ 1`: `C e^{β Λ.re / d} (1 + ‖Λ‖)^f ε^{M + P} = C (1 + ‖Λ‖)^P ε^M · σ^{P - β} (1 + ‖Λ‖)^f`, and
`σ^{P - β} (1 + ‖Λ‖)^f ≤ σ^f (1 + ‖Λ‖)^f = ε^f ≤ E^f` (`P - β ≥ f`, `σ ≤ 1`).
(2) Gevrey tail, `L ≤ j < J`: `X.fringe_gevrey` (its `G_π`) at `(j, R, q, ζ, w)` (`ζ ∈ ball 0 X.radius`):
`‖fringe‖ ≤ G_π^{j+1} j!`. With `j < J ≤ proportion e^{Λ.re} ≤ e^{Λ.re} / (8 max 1 G_π)` (hypothesis
`hprop`: `X.liftedProportion` is the least of the `1 / (8 max 1 G_π)`, `Finset.fold_min_le`),
`G_π^j j! σ^{dj} = ∏_{i ≤ j} (G_π i e^{-Λ.re}) ≤ (G_π L)^L e^{-L Λ.re} (1/8)^{j - L}`, so the tail is
`≤ C e^{-L Λ.re}`. Times the prefactor: `C e^{(β/d - L) Λ.re} (1 + ‖Λ‖)^f ≤ C (1 + ‖Λ‖)^P ε^M E^f`
(`d L ≥ L = M + P ≥ M + β + f`; if `f > P + M` use `e^{-(f - P - M) Λ.re / d} (1 + ‖Λ‖)^{f - P - M} ≤ E^f`).
Sum over the finitely many prefactors; `T` is the largest of the finitely many thresholds and
`constant` the sum of the constants. Source: `06-additive.tex:1385–1410` (positive-profile Taylor
removal with infinite-anchor jets, optimal `Q⁻¹` truncation by a proportional cutoff). -/
/-- At a bounded inner clock, in a lifted logarithm `Λ` of the outer clock with no condition on its
imaginary part, the fringe term of a charge at the optimal `Q⁻¹`-order and an anchor of the size of
`e^{Re Λ}` is approximated by the infinite-anchor profile term of order `M + P` up to
`(1 + ‖Λ‖)^P (e^{-Re Λ/d} (1 + ‖Λ‖))^M`, as long as the lifted small arguments stay in the
half-radius ball. `P` depends only on the prefactors of the charge. Source:
`06-additive.tex:1385–1410`. -/
theorem AdditiveChargeData.lifted_fringe_profile (X : AdditiveChargeData K model)
    (word : List (Fin a)) (upper : Bool) (n : ℕ) :
    ∃ P : ℕ, ∀ (B : ℝ) (M : ℕ),
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ X.liftedProportion word upper n →
      ∃ T constant : ℝ, 0 < constant ∧
      ∀ q : ℂ, q ∈ additiveInnerRoom X.threshold X.angle upper → ‖q‖ ≤ B →
      ∀ Λ : ℂ, T < Λ.re →
      chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) →
      ∀ w ∈ X.room, ∀ R : ℝ, Real.exp Λ.re ≤ 4 * R → R ≤ 4 * Real.exp Λ.re →
      ∀ J : ℕ, proportion * Real.exp Λ.re ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * Real.exp Λ.re →
        ‖chargeLiftedFringeTerm X.denominator (X.prefactors word upper n) (X.fringe word upper n)
              J R q Λ w -
            chargeLiftedProfileTerm X.denominator (M + P) (X.prefactors word upper n)
              (X.infinite word upper n) q Λ w‖ ≤
          constant * (1 + ‖Λ‖) ^ P * (Real.exp (-Λ.re / X.denominator) * (1 + ‖Λ‖)) ^ M := by
  classical
  choose Gi hGi0 hGi' using X.infinite_anchor word upper n
  choose Ci hCi0 hCi using hGi'
  set Gg : ℤ × ℤ × ℕ × ℕ → ℝ := fun p => (X.fringe_gevrey word upper n p).choose with hGgdef
  have hGgpos : ∀ p, 0 < Gg p := fun p => (X.fringe_gevrey word upper n p).choose_spec.1
  have hGgbd : ∀ (p : ℤ × ℤ × ℕ × ℕ) (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ)
      (w : ComplexSpace a), q ∈ additiveInnerRoom X.threshold X.angle upper → ‖q‖ < R →
        ζ ∈ Metric.ball 0 X.radius → w ∈ X.room → ‖ζ 0‖ ^ X.denominator * R < 64 * ‖q‖ →
          ‖X.fringe word upper n p j R q ζ w‖ ≤ Gg p ^ (j + 1) * (j.factorial : ℝ) :=
    fun p => (X.fringe_gevrey word upper n p).choose_spec.2
  have hLP : ∀ p ∈ X.prefactors word upper n,
      X.liftedProportion word upper n ≤ 1 / (8 * max 1 (Gg p)) := by
    intro p hp
    unfold AdditiveChargeData.liftedProportion
    rw [Finset.fold_min_le]
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hp, le_rfl⟩
  set PF := X.prefactors word upper n with hPF
  set P0 : ℕ := PF.sup fun p => (p.2.1 + p.2.2.2 : ℤ).toNat with hP0
  have hPπ : ∀ p ∈ PF, (p.2.1 : ℝ) + ((p.2.2.2 : ℕ) : ℝ) ≤ (P0 : ℝ) := by
    intro p hp
    have h1 : (p.2.1 + p.2.2.2 : ℤ).toNat ≤ P0 :=
      Finset.le_sup (f := fun p : ℤ × ℤ × ℕ × ℕ => (p.2.1 + p.2.2.2 : ℤ).toNat) hp
    have h2 : (p.2.1 + p.2.2.2 : ℤ) ≤ ((p.2.1 + p.2.2.2 : ℤ).toNat : ℤ) :=
      Int.self_le_toNat _
    have h3 : (p.2.1 + p.2.2.2 : ℤ) ≤ (P0 : ℤ) := h2.trans (by exact_mod_cast h1)
    have h4 : ((p.2.1 + p.2.2.2 : ℤ) : ℝ) ≤ (P0 : ℝ) := by exact_mod_cast h3
    push_cast at h4
    exact h4
  refine ⟨P0, fun B M proportion hprop0 hpropLe => ?_⟩
  have hd1n : 1 ≤ X.denominator := X.denominator_pos
  have hd1 : (1 : ℝ) ≤ (X.denominator : ℝ) := by exact_mod_cast hd1n
  set L : ℕ := M + P0 with hL
  set Cq : ℝ := |Real.log B| + Real.pi with hCq
  have hCq0 : 0 ≤ Cq := by rw [hCq]; exact add_nonneg (abs_nonneg _) Real.pi_pos.le
  set E : ℝ := 1 + X.radius / 2 with hE
  have hE0 : 0 < E := by rw [hE]; linarith [X.radius_positive]
  set Z1 : ℝ := |B| * (1 + Cq) with hZ1
  have hBZ0 : |B| ≤ Z1 := by
    rw [hZ1]; exact le_mul_of_one_le_right (abs_nonneg B) (by linarith)
  have hZ10 : 0 ≤ Z1 := le_trans (abs_nonneg B) hBZ0
  set Q : ℝ := 2 * (Z1 + 4) ^ L with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  set K0 : ℝ := 4 * (|B| + 1) + 2 * (L : ℝ) / proportion + 1 with hK0
  have hLprop : 0 ≤ 2 * (L : ℝ) / proportion := div_nonneg (by positivity) hprop0.le
  have hK0one : 1 ≤ K0 := by rw [hK0]; linarith [abs_nonneg B]
  obtain ⟨Cc, hCc⟩ : ∃ c : ℤ × ℤ × ℕ × ℕ → ℝ, ∀ p, c p =
      Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 *
        ((∑ j ∈ Finset.range L, Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ)) * Q +
          2 * (Gg p ^ (L + 1) * (L.factorial : ℝ))) * E ^ p.2.2.2 :=
    ⟨fun p => Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 *
        ((∑ j ∈ Finset.range L, Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ)) * Q +
          2 * (Gg p ^ (L + 1) * (L.factorial : ℝ))) * E ^ p.2.2.2, fun p => rfl⟩
  have hCcnn : ∀ p, 0 ≤ Cc p := by
    intro p
    rw [hCc p]
    have hS : 0 ≤ ∑ j ∈ Finset.range L, Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hCi0 p L).le (pow_nonneg (hGi0 p).le _)) (Nat.cast_nonneg _)
    have hG : 0 ≤ 2 * (Gg p ^ (L + 1) * (L.factorial : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (hGgpos p).le _) (Nat.cast_nonneg _))
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hCq0 _))
      (add_nonneg (mul_nonneg hS hQ0) hG)) (pow_nonneg hE0.le _)
  have hsum0 : 0 ≤ ∑ p ∈ PF, Cc p := Finset.sum_nonneg fun p _ => hCcnn p
  refine ⟨Real.log K0, 1 + ∑ p ∈ PF, Cc p, by linarith, ?_⟩
  intro q hq hqB Λ hT hζball w hw R hR1 hR2 J hJ1 hJ2
  -- basic real facts
  have hq' : X.threshold < q.re := by
    have h := hq
    simp only [additiveInnerRoom, Set.mem_ofPred_eq] at h
    exact h.1
  have hq1 : 1 ≤ ‖q‖ := by
    have h1 := Complex.abs_re_le_norm q
    have h2 := le_abs_self q.re
    linarith [X.threshold_large]
  have hqpos : 0 < ‖q‖ := by linarith
  have hlogK0 : 0 ≤ Real.log K0 := Real.log_nonneg hK0one
  have hx0 : 0 ≤ Λ.re := le_trans hlogK0 hT.le
  have hexpx : K0 < Real.exp Λ.re := by
    have h := Real.exp_lt_exp.2 hT
    rwa [Real.exp_log (show (0 : ℝ) < K0 by linarith)] at h
  have hexpos : 0 < Real.exp Λ.re := Real.exp_pos _
  have hK0big : 4 * (|B| + 1) < Real.exp Λ.re := by
    have : 4 * (|B| + 1) ≤ K0 := by rw [hK0]; linarith
    linarith
  have hqR : ‖q‖ < R := by
    have hB : ‖q‖ ≤ |B| := hqB.trans (le_abs_self B)
    linarith
  have hLJ : L ≤ J := by
    have h1 : 2 * (L : ℝ) / proportion < Real.exp Λ.re := by
      have : 2 * (L : ℝ) / proportion < K0 := by rw [hK0]; linarith [abs_nonneg B]
      linarith
    rw [div_lt_iff₀ hprop0] at h1
    have h2 : (L : ℝ) < J := by linarith
    exact_mod_cast h2.le
  obtain ⟨m, rfl⟩ : ∃ m, J = L + m := ⟨J - L, by omega⟩
  -- the difference is a sum over prefactors
  have hdecomp : chargeLiftedFringeTerm X.denominator PF (X.fringe word upper n) (L + m) R q Λ w -
      chargeLiftedProfileTerm X.denominator L PF (X.infinite word upper n) q Λ w =
      ∑ p ∈ PF, chargeLiftedPrefactor X.denominator p q Λ *
        (∑ j ∈ Finset.range (L + m),
            X.fringe word upper n p j R q (chargeLiftedArguments X.denominator q Λ) w *
              Complex.exp (-Λ) ^ j -
          ∑ j ∈ Finset.range L,
            chargeProfileSum L (X.infinite word upper n p j) q
              (chargeLiftedArguments X.denominator q Λ) w * Complex.exp (-Λ) ^ j) := by
    unfold chargeLiftedFringeTerm chargeLiftedProfileTerm
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hdecomp]
  generalize hζ : chargeLiftedArguments X.denominator q Λ = ζ at hζball ⊢
  have hζ0 : ζ 0 = Complex.exp ((Complex.log q - Λ) / (X.denominator : ℂ)) := by
    subst hζ; rfl
  have hζ1 : ζ 1 = Complex.exp ((Complex.log q - Λ) / (X.denominator : ℂ)) *
      (Λ - Complex.log q) := by
    subst hζ; rfl
  have hζ2 : ζ 2 = Complex.exp (-Λ / (X.denominator : ℂ)) * Λ := by
    subst hζ; rfl
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Λ.re / (X.denominator : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg hx0 (by linarith)
  have hyx : y ≤ Λ.re := by rw [hy]; exact div_le_self hx0 hd1
  have hσ0 : 0 < Real.exp (-y) := Real.exp_pos _
  have hσ1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hs1 : (1 : ℝ) ≤ 1 + ‖Λ‖ := by linarith [norm_nonneg Λ]
  have hs0 : (0 : ℝ) ≤ 1 + ‖Λ‖ := by linarith [norm_nonneg Λ]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-y) * (1 + ‖Λ‖) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; exact mul_nonneg hσ0.le hs0
  have hεE : ε ≤ E := by
    have hz2 : ‖ζ 2‖ = Real.exp (-y) * ‖Λ‖ := by
      rw [hζ2, lifted_zeta2_norm, neg_div, ← hy]
    have hz2lt : ‖ζ 2‖ < X.radius / 2 :=
      lt_of_le_of_lt (norm_le_pi_norm ζ 2) (mem_ball_zero_iff.1 hζball)
    calc ε = Real.exp (-y) + ‖ζ 2‖ := by rw [hε, hz2]; ring
      _ ≤ 1 + X.radius / 2 := by linarith
      _ = E := hE.symm
  have hεE' : Real.exp (-y) * (1 + ‖Λ‖) ≤ E := by rw [← hε]; exact hεE
  -- the zeroth small argument
  have hζ0norm : ‖ζ 0‖ = Real.exp (Real.log ‖q‖ / (X.denominator : ℝ)) * Real.exp (-y) := by
    rw [hζ0, lifted_zeta0_norm, neg_div, ← hy]
  have hζ0B : ‖ζ 0‖ ≤ |B| * Real.exp (-y) := by
    have h1 : Real.exp (Real.log ‖q‖ / (X.denominator : ℝ)) ≤ ‖q‖ := by
      calc Real.exp (Real.log ‖q‖ / (X.denominator : ℝ)) ≤ Real.exp (Real.log ‖q‖) :=
            Real.exp_le_exp.2 (div_le_self (Real.log_nonneg hq1) hd1)
        _ = ‖q‖ := Real.exp_log hqpos
    rw [hζ0norm]
    calc Real.exp (Real.log ‖q‖ / (X.denominator : ℝ)) * Real.exp (-y)
        ≤ ‖q‖ * Real.exp (-y) := mul_le_mul_of_nonneg_right h1 hσ0.le
      _ ≤ |B| * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (hqB.trans (le_abs_self B)) hσ0.le
  have hζ0ε : ‖ζ 0‖ ≤ |B| * ε := by
    rw [hε]
    calc ‖ζ 0‖ ≤ |B| * Real.exp (-y) := hζ0B
      _ ≤ |B| * (Real.exp (-y) * (1 + ‖Λ‖)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hσ0.le hs1) (abs_nonneg B)
  have hζpow : ‖ζ 0‖ ^ X.denominator * R < 64 * ‖q‖ := by
    rw [hζ0, lifted_zeta0_pow X.denominator hd1n q Λ hq1]
    have hex : Real.exp (-Λ.re) * Real.exp Λ.re = 1 := by rw [← Real.exp_add]; simp
    have h4 : ‖q‖ * Real.exp (-Λ.re) * R ≤ ‖q‖ * Real.exp (-Λ.re) * (4 * Real.exp Λ.re) :=
      mul_le_mul_of_nonneg_left hR2 (mul_nonneg hqpos.le (Real.exp_pos _).le)
    have h5 : ‖q‖ * Real.exp (-Λ.re) * (4 * Real.exp Λ.re) = 4 * ‖q‖ := by
      calc ‖q‖ * Real.exp (-Λ.re) * (4 * Real.exp Λ.re)
          = 4 * ‖q‖ * (Real.exp (-Λ.re) * Real.exp Λ.re) := by ring
        _ = 4 * ‖q‖ := by rw [hex, mul_one]
    linarith
  -- the first small argument at the lifted point
  have hΛlog : ‖Λ - Complex.log q‖ ≤ (1 + Cq) * (1 + ‖Λ‖) := by
    have h1 := norm_sub_le Λ (Complex.log q)
    have h2 : ‖Complex.log q‖ ≤ Cq := by rw [hCq]; exact lifted_log_norm_le B q hq1 hqB
    nlinarith [mul_nonneg hCq0 (norm_nonneg Λ), norm_nonneg Λ]
  have hζ1norm : ‖ζ 1‖ = ‖ζ 0‖ * ‖Λ - Complex.log q‖ := by
    rw [hζ1, hζ0, norm_mul]
  have hζ1ε : ‖ζ 1‖ ≤ Z1 * ε := by
    rw [hζ1norm, hZ1, hε]
    calc ‖ζ 0‖ * ‖Λ - Complex.log q‖ ≤ (|B| * Real.exp (-y)) * ((1 + Cq) * (1 + ‖Λ‖)) :=
          mul_le_mul hζ0B hΛlog (norm_nonneg _) (mul_nonneg (abs_nonneg B) hσ0.le)
      _ = |B| * (1 + Cq) * (Real.exp (-y) * (1 + ‖Λ‖)) := by ring
  -- the inverse anchor
  have hRpos : 0 < R := by linarith
  have hRinv : R⁻¹ ≤ 4 * ε := by
    have h1 : R⁻¹ * Real.exp Λ.re ≤ 4 := by
      calc R⁻¹ * Real.exp Λ.re ≤ R⁻¹ * (4 * R) :=
            mul_le_mul_of_nonneg_left hR1 (inv_nonneg.2 hRpos.le)
        _ = 4 := by rw [mul_comm 4 R, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
    have h2 : R⁻¹ = R⁻¹ * Real.exp Λ.re * Real.exp (-Λ.re) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have h3 : R⁻¹ ≤ 4 * Real.exp (-Λ.re) := by
      calc R⁻¹ = R⁻¹ * Real.exp Λ.re * Real.exp (-Λ.re) := h2
        _ ≤ 4 * Real.exp (-Λ.re) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h4 : Real.exp (-Λ.re) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-y) ≤ ε := by
      rw [hε]; exact le_mul_of_one_le_right hσ0.le hs1
    linarith
  -- the common bound of the infinite-anchor error
  obtain ⟨Mx, hMx⟩ : ∃ M' : ℝ, M' = max ‖ζ 0‖ ‖ζ 1‖ ^ L + R⁻¹ ^ L := ⟨_, rfl⟩
  have hMx0 : 0 ≤ Mx := by
    rw [hMx]
    exact add_nonneg (pow_nonneg (le_trans (norm_nonneg (ζ 0)) (le_max_left _ _)) _)
      (pow_nonneg (inv_nonneg.2 hRpos.le) _)
  have hMxQ : Mx ≤ Q * ε ^ L := by
    have hA : ‖ζ 0‖ ≤ (Z1 + 4) * ε :=
      le_trans hζ0ε (mul_le_mul_of_nonneg_right (by linarith) hε0)
    have hB' : ‖ζ 1‖ ≤ (Z1 + 4) * ε :=
      le_trans hζ1ε (mul_le_mul_of_nonneg_right (by linarith) hε0)
    have hC' : R⁻¹ ≤ (Z1 + 4) * ε :=
      le_trans hRinv (mul_le_mul_of_nonneg_right (by linarith) hε0)
    have hmax : max ‖ζ 0‖ ‖ζ 1‖ ≤ (Z1 + 4) * ε := max_le hA hB'
    have key : Mx ≤ 2 * ((Z1 + 4) * ε) ^ L := by
      rw [hMx]
      have h1 := pow_le_pow_left₀ (le_trans (norm_nonneg (ζ 0)) (le_max_left _ _)) hmax L
      have h2 := pow_le_pow_left₀ (inv_nonneg.2 hRpos.le) hC' L
      linarith
    calc Mx ≤ 2 * ((Z1 + 4) * ε) ^ L := key
      _ = Q * ε ^ L := by rw [hQ, mul_pow]; ring
  -- hypotheses of the two Gevrey-type estimates at the lifted point
  have hζball' : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) X.radius :=
    Metric.ball_subset_ball (by linarith [X.radius_positive]) hζball
  have hFbd : ∀ p j, ‖X.fringe word upper n p j R q ζ w‖ ≤
      Gg p ^ (j + 1) * (j.factorial : ℝ) :=
    fun p j => hGgbd p j R q ζ w hq hqR hζball' hw hζpow
  have hDbd : ∀ p j, ‖X.fringe word upper n p j R q ζ w -
      chargeProfileSum L (X.infinite word upper n p j) q ζ w‖ ≤
        Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ) * Mx := by
    intro p j
    rw [hMx]
    exact hCi p L j R q ζ w hq hqR hζball hw hζpow
  have hEn : ‖Complex.exp (-Λ)‖ = Real.exp (-Λ.re) := by
    rw [Complex.norm_exp, Complex.neg_re]
  have he1 : ‖Complex.exp (-Λ)‖ ≤ 1 := by
    rw [hEn]; exact Real.exp_le_one_iff.2 (by linarith)
  have hJratio : ∀ p ∈ PF, Gg p * ((L + m : ℕ) : ℝ) * ‖Complex.exp (-Λ)‖ ≤ 1 / 2 := by
    intro p hp
    rw [hEn]
    have hJb : ((L + m : ℕ) : ℝ) ≤ (1 / (8 * max 1 (Gg p))) * Real.exp Λ.re :=
      le_trans hJ2 (mul_le_mul_of_nonneg_right (le_trans hpropLe (hLP p hp)) hexpos.le)
    have hc : 0 < max 1 (Gg p) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hGc : Gg p ≤ max 1 (Gg p) := le_max_right _ _
    have hmul : Real.exp Λ.re * Real.exp (-Λ.re) = 1 := by rw [← Real.exp_add]; simp
    calc Gg p * ((L + m : ℕ) : ℝ) * Real.exp (-Λ.re)
        ≤ Gg p * ((1 / (8 * max 1 (Gg p))) * Real.exp Λ.re) * Real.exp (-Λ.re) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJb (hGgpos p).le)
            (Real.exp_pos _).le
      _ = Gg p / (8 * max 1 (Gg p)) * (Real.exp Λ.re * Real.exp (-Λ.re)) := by ring
      _ = Gg p / (8 * max 1 (Gg p)) := by rw [hmul, mul_one]
      _ ≤ 1 / 8 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
      _ ≤ 1 / 2 := by norm_num
  -- the core estimate for one prefactor
  have hcore : ∀ p ∈ PF,
      ‖∑ j ∈ Finset.range (L + m), X.fringe word upper n p j R q ζ w * Complex.exp (-Λ) ^ j -
        ∑ j ∈ Finset.range L,
          chargeProfileSum L (X.infinite word upper n p j) q ζ w * Complex.exp (-Λ) ^ j‖ ≤
      (∑ j ∈ Finset.range L, Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ) * Mx) +
        2 * (Gg p ^ (L + 1) * (L.factorial : ℝ) * Real.exp (-Λ.re) ^ L) := by
    intro p hp
    have h := lifted_core_bound (fun j => X.fringe word upper n p j R q ζ w)
      (fun j => chargeProfileSum L (X.infinite word upper n p j) q ζ w) (Complex.exp (-Λ))
      (Gg p) (Gi p) (Ci p L) Mx L m (hGgpos p).le (hGi0 p).le (hCi0 p L).le hMx0 he1
      (fun j => hFbd p j) (fun j => hDbd p j) (hJratio p hp)
    rw [hEn] at h
    exact h
  have hpref : ∀ p ∈ PF, ‖chargeLiftedPrefactor X.denominator p q Λ‖ ≤
      Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 *
        (Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2) := by
    intro p _
    have h := lifted_prefactor_norm X.denominator hd1n B p q Λ hq1 hqB
    rw [← hCq, mul_div_assoc, ← hy] at h
    calc ‖chargeLiftedPrefactor X.denominator p q Λ‖ ≤ _ := h
      _ = Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 *
          (Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2) := by ring
  -- the bound for one prefactor
  have hpbound : ∀ p ∈ PF,
      ‖chargeLiftedPrefactor X.denominator p q Λ *
        (∑ j ∈ Finset.range (L + m),
            X.fringe word upper n p j R q ζ w * Complex.exp (-Λ) ^ j -
          ∑ j ∈ Finset.range L,
            chargeProfileSum L (X.infinite word upper n p j) q ζ w * Complex.exp (-Λ) ^ j)‖ ≤
        Cc p * ((1 + ‖Λ‖) ^ P0 * ε ^ M) := by
    intro p hp
    obtain ⟨Sp, hSp⟩ : ∃ s : ℝ,
        s = ∑ j ∈ Finset.range L, Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ) := ⟨_, rfl⟩
    have hSp0 : 0 ≤ Sp := by
      rw [hSp]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hCi0 p L).le (pow_nonneg (hGi0 p).le _)) (Nat.cast_nonneg _)
    have hSM : ∑ j ∈ Finset.range L, Ci p L * Gi p ^ (j + 1) * (j.factorial : ℝ) * Mx =
        Sp * Mx := by
      rw [hSp, Finset.sum_mul]
    have hD' : ‖∑ j ∈ Finset.range (L + m), X.fringe word upper n p j R q ζ w *
          Complex.exp (-Λ) ^ j -
        ∑ j ∈ Finset.range L,
          chargeProfileSum L (X.infinite word upper n p j) q ζ w * Complex.exp (-Λ) ^ j‖ ≤
        Sp * (Q * ε ^ L) +
          2 * (Gg p ^ (L + 1) * (L.factorial : ℝ) * Real.exp (-Λ.re) ^ L) := by
      have h1 := hcore p hp
      rw [hSM] at h1
      have h2 : Sp * Mx ≤ Sp * (Q * ε ^ L) := mul_le_mul_of_nonneg_left hMxQ hSp0
      linarith
    have hK := lifted_exp_bounds (p.2.1 : ℝ) p.2.2.2 M P0 (hPπ p hp) y Λ.re (1 + ‖Λ‖) E
      hy0 hyx hs1 hεE'
    rw [← hε] at hK
    have hX1 : Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2 * ε ^ L ≤
        E ^ p.2.2.2 * (ε ^ M * (1 + ‖Λ‖) ^ P0) := hK.1
    have hX2 : Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2 * Real.exp (-Λ.re) ^ L ≤
        E ^ p.2.2.2 * (ε ^ M * (1 + ‖Λ‖) ^ P0) := hK.2
    have hA0 : 0 ≤ Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2 :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hs0 _)
    have hKp0 : 0 ≤ Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hCq0 _)
    have hG0 : 0 ≤ Gg p ^ (L + 1) * (L.factorial : ℝ) :=
      mul_nonneg (pow_nonneg (hGgpos p).le _) (Nat.cast_nonneg _)
    have c1 : 0 ≤ Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 * (Sp * Q) :=
      mul_nonneg hKp0 (mul_nonneg hSp0 hQ0)
    have c2 : 0 ≤ Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 *
        (2 * (Gg p ^ (L + 1) * (L.factorial : ℝ))) :=
      mul_nonneg hKp0 (mul_nonneg (by norm_num) hG0)
    rw [norm_mul]
    refine (mul_le_mul (hpref p hp) hD' (norm_nonneg _) (mul_nonneg hKp0 hA0)).trans ?_
    calc _ = (Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 * (Sp * Q)) *
          ((Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2) * ε ^ L) +
        (Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 * (2 * (Gg p ^ (L + 1) * (L.factorial : ℝ)))) *
          ((Real.exp ((p.2.1 : ℝ) * y) * (1 + ‖Λ‖) ^ p.2.2.2) * Real.exp (-Λ.re) ^ L) := by
          ring
      _ ≤ (Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 * (Sp * Q)) *
          (E ^ p.2.2.2 * (ε ^ M * (1 + ‖Λ‖) ^ P0)) +
        (Real.exp (|(p.1 : ℝ)| * Cq) * Cq ^ p.2.2.1 * (2 * (Gg p ^ (L + 1) * (L.factorial : ℝ)))) *
          (E ^ p.2.2.2 * (ε ^ M * (1 + ‖Λ‖) ^ P0)) :=
          add_le_add (mul_le_mul_of_nonneg_left hX1 c1) (mul_le_mul_of_nonneg_left hX2 c2)
      _ = Cc p * ((1 + ‖Λ‖) ^ P0 * ε ^ M) := by
          rw [hCc p, ← hSp]
          ring
  -- assemble the estimate
  have hgoalRHS : Real.exp (-Λ.re / (X.denominator : ℝ)) * (1 + ‖Λ‖) = ε := by
    rw [hε, neg_div, ← hy]
  rw [hgoalRHS]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p hp => hpbound p hp).trans ?_
  rw [← Finset.sum_mul]
  have hW : 0 ≤ (1 + ‖Λ‖) ^ P0 * ε ^ M := mul_nonneg (pow_nonneg hs0 _) (pow_nonneg hε0 _)
  calc (∑ p ∈ PF, Cc p) * ((1 + ‖Λ‖) ^ P0 * ε ^ M)
      ≤ (1 + ∑ p ∈ PF, Cc p) * ((1 + ‖Λ‖) ^ P0 * ε ^ M) :=
        mul_le_mul_of_nonneg_right (by linarith) hW
    _ = (1 + ∑ p ∈ PF, Cc p) * (1 + ‖Λ‖) ^ P0 * ε ^ M := by ring

end Hilbert16.AdditiveA
