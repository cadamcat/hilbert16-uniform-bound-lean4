import Hilbert16.AdditiveA.ChargeData
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Bounds on the infinite-anchor jets of charge data -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- The exponential `exp (2π i / L)` is a root of unity of order `L`. -/
private lemma exp_root_pow {L : ℕ} (hL : L ≠ 0) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) ^ L = 1 := by
  rw [← Complex.exp_nat_mul]
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have h : (L : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

/-- The exponential `exp (2π i / L)` has modulus one. -/
private lemma exp_root_norm {L : ℕ} :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / (L : ℂ) =
      ((2 * Real.pi / L : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- A power of `exp (2π i / L)` equals one only when `L` divides the exponent. -/
private lemma exp_root_dvd {L : ℕ} (hL : L ≠ 0) {m : ℕ}
    (h : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) ^ m = 1) : L ∣ m := by
  rw [← Complex.exp_nat_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hX : (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) ≠ 0 := div_ne_zero hpi hLc
  have hLX : (L : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
  have hkey : ((m : ℂ) - (n : ℂ) * (L : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) = 0 := by
    linear_combination hn - (n : ℂ) * hLX
  have hmnl : (m : ℂ) = (n : ℂ) * (L : ℂ) := by
    have h0 := (mul_eq_zero.mp hkey).resolve_right hX
    linear_combination h0
  have hZ : ((m : ℤ) : ℂ) = (((L : ℤ) * n : ℤ) : ℂ) := by
    push_cast
    linear_combination hmnl
  have hZ' : (m : ℤ) = (L : ℤ) * n := by exact_mod_cast hZ
  have hZd : (L : ℤ) ∣ (m : ℤ) := ⟨n, hZ'⟩
  exact_mod_cast hZd

/-- Orthogonality of a root of unity: for `i, α < L` the sum over `k < L` of
`(ω^i ω^(L-α))^k` is `L` when `i = α` and vanishes otherwise. -/
private lemma root_geomSum {L : ℕ} {ω : ℂ} (hpow : ω ^ L = 1)
    (hdvd : ∀ m : ℕ, ω ^ m = 1 → L ∣ m) {i α : ℕ} (hi : i < L) (hα : α < L) :
    ∑ k ∈ Finset.range L, (ω ^ i * ω ^ (L - α)) ^ k = if i = α then (L : ℂ) else 0 := by
  rw [← pow_add]
  split_ifs with h
  · rw [h]
    have hlen : α + (L - α) = L := by omega
    rw [hlen, hpow]
    simp
  · have hne : ω ^ (i + (L - α)) ≠ 1 := by
      intro h1
      have hd := hdvd _ h1
      have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      exact h (by omega)
    have hpowL : (ω ^ (i + (L - α))) ^ L = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
    rw [geom_sum_eq hne, hpowL, sub_self, zero_div]

/-- Discrete Fourier identity on the grid of roots of unity: the double sum of the
two-variable polynomial with coefficients `b i j` (over all `i, j < L`) against the characters
`(ω^(L-α₀))^k (ω^(L-α₁))^l` equals `L²` times `b α₀ α₁ z^(α₀+α₁)`. -/
private lemma root_square_sum {L : ℕ} {ω : ℂ} (hpow : ω ^ L = 1)
    (hdvd : ∀ m : ℕ, ω ^ m = 1 → L ∣ m) (b : ℕ → ℕ → ℂ) (z : ℂ) {α₀ α₁ : ℕ}
    (h₀ : α₀ < L) (h₁ : α₁ < L) :
    ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L,
        (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, b i j * (z * ω ^ k) ^ i * (z * ω ^ l) ^ j) *
          (ω ^ (L - α₀)) ^ k * (ω ^ (L - α₁)) ^ l =
      (L : ℂ) ^ 2 * (b α₀ α₁ * z ^ α₀ * z ^ α₁) := by
  have hterm : ∀ k l : ℕ,
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, b i j * (z * ω ^ k) ^ i * (z * ω ^ l) ^ j) *
          (ω ^ (L - α₀)) ^ k * (ω ^ (L - α₁)) ^ l =
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          (b i j * z ^ i * z ^ j) * ((ω ^ i * ω ^ (L - α₀)) ^ k * (ω ^ j * ω ^ (L - α₁)) ^ l) := by
    intro k l
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hgeom : ∀ i j : ℕ,
      (∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L,
          (b i j * z ^ i * z ^ j) * ((ω ^ i * ω ^ (L - α₀)) ^ k * (ω ^ j * ω ^ (L - α₁)) ^ l)) =
        (b i j * z ^ i * z ^ j) *
          ((∑ k ∈ Finset.range L, (ω ^ i * ω ^ (L - α₀)) ^ k) *
            (∑ l ∈ Finset.range L, (ω ^ j * ω ^ (L - α₁)) ^ l)) := by
    intro i j
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L,
        (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, b i j * (z * ω ^ k) ^ i * (z * ω ^ l) ^ j) *
          (ω ^ (L - α₀)) ^ k * (ω ^ (L - α₁)) ^ l
      = ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L, ∑ i ∈ Finset.range L,
          ∑ j ∈ Finset.range L,
            (b i j * z ^ i * z ^ j) * ((ω ^ i * ω ^ (L - α₀)) ^ k * (ω ^ j * ω ^ (L - α₁)) ^ l) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l))
    _ = ∑ k ∈ Finset.range L, ∑ i ∈ Finset.range L, ∑ l ∈ Finset.range L,
          ∑ j ∈ Finset.range L,
            (b i j * z ^ i * z ^ j) * ((ω ^ i * ω ^ (L - α₀)) ^ k * (ω ^ j * ω ^ (L - α₁)) ^ l) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ i ∈ Finset.range L, ∑ k ∈ Finset.range L, ∑ l ∈ Finset.range L,
          ∑ j ∈ Finset.range L,
            (b i j * z ^ i * z ^ j) * ((ω ^ i * ω ^ (L - α₀)) ^ k * (ω ^ j * ω ^ (L - α₁)) ^ l) :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
          ∑ l ∈ Finset.range L,
            (b i j * z ^ i * z ^ j) * ((ω ^ i * ω ^ (L - α₀)) ^ k * (ω ^ j * ω ^ (L - α₁)) ^ l) :=
        Finset.sum_congr rfl (fun i _ =>
          (Finset.sum_congr rfl (fun k _ => Finset.sum_comm)).trans Finset.sum_comm)
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          (b i j * z ^ i * z ^ j) *
            ((∑ k ∈ Finset.range L, (ω ^ i * ω ^ (L - α₀)) ^ k) *
              (∑ l ∈ Finset.range L, (ω ^ j * ω ^ (L - α₁)) ^ l)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hgeom i j))
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          (b i j * z ^ i * z ^ j) *
            ((if i = α₀ then (L : ℂ) else 0) * (if j = α₁ then (L : ℂ) else 0)) :=
        Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by
          rw [root_geomSum hpow hdvd (Finset.mem_range.mp hi) h₀,
            root_geomSum hpow hdvd (Finset.mem_range.mp hj) h₁]))
    _ = (L : ℂ) ^ 2 * (b α₀ α₁ * z ^ α₀ * z ^ α₁) := by
        rw [Finset.sum_eq_single α₀ (fun i _ hi => by simp [hi])
          (fun h => absurd (Finset.mem_range.mpr h₀) h)]
        rw [Finset.sum_eq_single α₁ (fun j _ hj => by simp [hj])
          (fun h => absurd (Finset.mem_range.mpr h₁) h)]
        simp only [ite_true]
        ring

/-- Coefficient extraction on a torus. If the polynomial `∑_{i+j<L} a i j (ρ ω^k)^i (ρ ω^l)^j`
is bounded by `M` at all grid points `k, l < L` of roots of unity of order `L`, then
`‖a α₀ α₁‖ ρ^(α₀+α₁) ≤ M` whenever `α₀ + α₁ < L`. -/
private lemma root_coeff_le {L : ℕ} {ω : ℂ} (hL : 0 < L) (hpow : ω ^ L = 1)
    (hnorm : ‖ω‖ = 1) (hdvd : ∀ m : ℕ, ω ^ m = 1 → L ∣ m) (a : ℕ → ℕ → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) {α₀ α₁ : ℕ} (hα : α₀ + α₁ < L) {M : ℝ}
    (hM : ∀ k ∈ Finset.range L, ∀ l ∈ Finset.range L,
      ‖∑ i ∈ Finset.range L, ∑ j ∈ Finset.range (L - i),
        a i j * ((ρ : ℂ) * ω ^ k) ^ i * ((ρ : ℂ) * ω ^ l) ^ j‖ ≤ M) :
    ‖a α₀ α₁‖ * ρ ^ (α₀ + α₁) ≤ M := by
  have htri : ∀ k l : ℕ,
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range (L - i),
        a i j * ((ρ : ℂ) * ω ^ k) ^ i * ((ρ : ℂ) * ω ^ l) ^ j) =
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (if i + j < L then a i j else 0) * ((ρ : ℂ) * ω ^ k) ^ i * ((ρ : ℂ) * ω ^ l) ^ j := by
    intro k l
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < L := Finset.mem_range.mp hi
    have hfilt : (Finset.range L).filter (fun j => i + j < L) = Finset.range (L - i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        omega
      · intro h
        exact ⟨by omega, by omega⟩
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  have hnu : ∀ e m : ℕ, ‖(ω ^ e) ^ m‖ = 1 := fun e m => by
    rw [norm_pow, norm_pow, hnorm, one_pow, one_pow]
  have hterm : ∀ k ∈ Finset.range L, ∀ l ∈ Finset.range L,
      ‖(∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          (if i + j < L then a i j else 0) * ((ρ : ℂ) * ω ^ k) ^ i * ((ρ : ℂ) * ω ^ l) ^ j) *
        (ω ^ (L - α₀)) ^ k * (ω ^ (L - α₁)) ^ l‖ ≤ M := by
    intro k hk l hl
    rw [norm_mul, norm_mul, hnu, hnu, mul_one, mul_one, ← htri k l]
    exact hM k hk l hl
  have hsq := root_square_sum hpow hdvd (fun i j => if i + j < L then a i j else 0) (ρ : ℂ)
    (α₀ := α₀) (α₁ := α₁) (by omega) (by omega)
  rw [if_pos hα] at hsq
  have hnorm_eq : ‖(L : ℂ) ^ 2 * (a α₀ α₁ * (ρ : ℂ) ^ α₀ * (ρ : ℂ) ^ α₁)‖ =
      (L : ℝ) ^ 2 * (‖a α₀ α₁‖ * ρ ^ (α₀ + α₁)) := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, pow_add]
    ring
  have hfinal : ‖(L : ℂ) ^ 2 * (a α₀ α₁ * (ρ : ℂ) ^ α₀ * (ρ : ℂ) ^ α₁)‖ ≤
      (L : ℝ) * ((L : ℝ) * M) := by
    rw [← hsq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l hl => hterm k hk l hl)).trans ?_)
    simp [Finset.sum_const, Finset.card_range]
  rw [hnorm_eq] at hfinal
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hL) 2
  have hX : (L : ℝ) ^ 2 * (‖a α₀ α₁‖ * ρ ^ (α₀ + α₁)) ≤ (L : ℝ) ^ 2 * M := by
    have h2 : (L : ℝ) * ((L : ℝ) * M) = (L : ℝ) ^ 2 * M := by ring
    linarith
  exact le_of_mul_le_mul_left hX hL2

/- Proof sketch (the Cauchy estimate on a torus of the profile variables). Fix the indices, put
`d := X.denominator`, `ρ := min 1 (X.radius / 4)` (so `0 < ρ ≤ 1` and `ρ < X.radius / 2`) and
`L := α 0 + α 1 + 1`. Take `G₁` from `X.fringe_gevrey word upper n π` and `G₂, C₂` from
`X.infinite_anchor word upper n π` at order `L`. For `q` in the inner room, `1 < X.threshold < q.re`
gives `1 < ‖q‖`; put `R_q := 32 ‖q‖ / ρ ^ d`, so `‖q‖ < R_q` and `R_q⁻¹ ≤ 1`.
For `ζ' ∈ ball 0 (X.radius / 2)`, `w ∈ X.room` and `θ₀, θ₁` real, the point
`ζ := ![ρ e^{iθ₀}, ρ e^{iθ₁}, ζ' 0, ζ' 1, ζ' 2]` lies in `ball 0 (X.radius / 2) ⊆ ball 0 X.radius`
(sup norm), `chargeTail ζ = ζ'` (`funext`, `Fin` cases), and `‖ζ 0‖ ^ d * R_q = 32 ‖q‖ < 64 ‖q‖`. So
`fringe_gevrey` and `infinite_anchor` apply at `(R_q, q, ζ, w)` and give
`‖chargeProfileSum L (X.infinite word upper n π jQ) q ζ w‖ ≤ G₁^{jQ+1} jQ! + C₂ G₂^{jQ+1} jQ! (ρ^L + 1) =: B₀`
(`max ‖ζ 0‖ ‖ζ 1‖ = ρ ≤ 1`). `chargeProfileSum L c q ζ w` is the polynomial
`∑_{i + j < L} c ![i, j] q ζ' w ζ₀^i ζ₁^j` in `(ζ₀, ζ₁)` (`chargeProfileSum`), and `α` is one of its
indices (`α 0 + α 1 < L`). Its coefficient is recovered by a discrete Fourier sum over `L`-th roots of
unity `ω = e^{2πi/L}`: `c α ρ^{α 0 + α 1} = L⁻² ∑_{k, l < L} p(ρ ω^k, ρ ω^l) ω^{-k α 0 - l α 1}`
(orthogonality `∑_{k < L} ω^{k m} = 0` for `0 < m < L`, `|m| < L` for the exponent differences), or by the
Cauchy integral on the torus. Hence `‖X.infinite word upper n π jQ α q ζ' w‖ ≤ B₀ / ρ^{α 0 + α 1}`,
uniform in `q`, `ζ'`, `w`. Source: `06-additive.tex:778–779,783–784,963–968` (the infinite-anchor
jets have the Gevrey bounds of the finite ones, on the whole inner room). -/
/-- The infinite-anchor profile jets of charge data are bounded on the whole inner room, on the
half-radius ball of the three analytic arguments and on the bounded room, with one constant for each
charge, prefactor, `Q⁻¹`-degree and profile index. Source: `06-additive.tex:778–779,783–784,963–968`. -/
theorem AdditiveChargeData.infinite_bound (X : AdditiveChargeData K model) (word : List (Fin a))
    (upper : Bool) (n : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (jQ : ℕ) (α : Fin 2 → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ additiveInnerRoom X.threshold X.angle upper,
      ∀ ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (X.radius / 2), ∀ w ∈ X.room,
        ‖X.infinite word upper n π jQ α q ζ' w‖ ≤ C := by
  obtain ⟨G₁, hG₁, hfr⟩ := X.fringe_gevrey word upper n π
  obtain ⟨G₂, hG₂, hanc⟩ := X.infinite_anchor word upper n π
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = α 0 + α 1 + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂, hancL⟩ := hanc L
  have hrad : 0 < X.radius := X.radius_positive
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min 1 (X.radius / 4) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_min one_pos (by linarith)
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]
    exact min_le_left _ _
  have hρr : ρ ≤ X.radius / 4 := by
    rw [hρdef]
    exact min_le_right _ _
  have hfact : (0 : ℝ) < (jQ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos jQ
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) +
      2 * (C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ)) := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]
    have h1 : 0 < G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := mul_pos (pow_pos hG₁ _) hfact
    have h2 : 0 < C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_pos (mul_pos hC₂ (pow_pos hG₂ _)) hfact
    linarith
  refine ⟨B / ρ ^ (α 0 + α 1), div_pos hB (pow_pos hρpos _), ?_⟩
  intro q hq ζ' hζ' w hw
  have hq1 : 1 < ‖q‖ := by
    have h1 : 1 < q.re := lt_trans X.threshold_large hq.1
    exact lt_of_lt_of_le h1 (Complex.re_le_norm q)
  have hq0 : 0 < ‖q‖ := by linarith
  have hρd : 0 < ρ ^ X.denominator := pow_pos hρpos _
  have hρd0 : ρ ^ X.denominator ≠ 0 := hρd.ne'
  have hρd1 : ρ ^ X.denominator ≤ 1 := pow_le_one₀ hρpos.le hρ1
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 32 * ‖q‖ / ρ ^ X.denominator := ⟨_, rfl⟩
  have hkey : ρ ^ X.denominator * R = 32 * ‖q‖ := by
    rw [hRdef]
    field_simp
  have hR32 : 32 * ‖q‖ ≤ R := by
    rw [hRdef, le_div_iff₀ hρd]
    have := mul_le_mul_of_nonneg_left hρd1 (by linarith : (0 : ℝ) ≤ 32 * ‖q‖)
    linarith
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hqR : ‖q‖ < R := by linarith
  have hζ'i : ∀ i, ‖ζ' i‖ < X.radius / 2 :=
    (pi_norm_lt_iff (show (0 : ℝ) < X.radius / 2 by linarith)).mp (mem_ball_zero_iff.mp hζ')
  -- torus bound on the profile polynomial
  have htorus : ∀ ζ : Fin 5 → ℂ, ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (X.radius / 2) →
      ‖ζ 0‖ ≤ ρ → ‖ζ 1‖ ≤ ρ → chargeTail ζ = ζ' →
      ‖chargeProfileSum L (X.infinite word upper n π jQ) q ζ w‖ ≤ B := by
    intro ζ hζ h0 h1 hT
    have hζ0 : ‖ζ 0‖ ^ X.denominator * R < 64 * ‖q‖ := by
      have h0pow : ‖ζ 0‖ ^ X.denominator ≤ ρ ^ X.denominator :=
        pow_le_pow_left₀ (norm_nonneg _) h0 _
      have := mul_le_mul_of_nonneg_right h0pow hRpos.le
      linarith
    have hζR : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) X.radius :=
      Metric.ball_subset_ball (by linarith) hζ
    have hF := hfr jQ R q ζ w hq hqR hζR hw hζ0
    have hA := hancL jQ R q ζ w hq hqR hζ hw hζ0
    have hmax1 : max ‖ζ 0‖ ‖ζ 1‖ ≤ 1 := max_le (h0.trans hρ1) (h1.trans hρ1)
    have hmax0 : 0 ≤ max ‖ζ 0‖ ‖ζ 1‖ := le_max_of_le_left (norm_nonneg _)
    have e1 : max ‖ζ 0‖ ‖ζ 1‖ ^ L ≤ 1 := pow_le_one₀ hmax0 hmax1
    have e2 : R⁻¹ ^ L ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hRpos.le) hRinv
    have hbr : max ‖ζ 0‖ ‖ζ 1‖ ^ L + R⁻¹ ^ L ≤ 2 := by linarith
    have hpos : 0 ≤ C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      (mul_pos (mul_pos hC₂ (pow_pos hG₂ (jQ + 1))) hfact).le
    have hmul : C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ L + R⁻¹ ^ L) ≤
        2 * (C₂ * G₂ ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hbr hpos
      linarith
    have hA' := hA.trans hmul
    have hsplit : ‖chargeProfileSum L (X.infinite word upper n π jQ) q ζ w‖ ≤
        ‖X.fringe word upper n π jQ R q ζ w‖ +
          ‖X.fringe word upper n π jQ R q ζ w -
            chargeProfileSum L (X.infinite word upper n π jQ) q ζ w‖ := by
      have := norm_sub_le (X.fringe word upper n π jQ R q ζ w)
        (X.fringe word upper n π jQ R q ζ w -
          chargeProfileSum L (X.infinite word upper n π jQ) q ζ w)
      rw [sub_sub_cancel] at this
      exact this
    linarith
  -- Fourier coefficients of the profile polynomial
  have hLpos : 0 < L := by omega
  have hLne : L ≠ 0 := by omega
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℂ, ω = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (L : ℂ)) :=
    ⟨_, rfl⟩
  have hpow : ω ^ L = 1 := by
    rw [hωdef]
    exact exp_root_pow hLne
  have hnorm : ‖ω‖ = 1 := by
    rw [hωdef]
    exact exp_root_norm
  have hdvd : ∀ m : ℕ, ω ^ m = 1 → L ∣ m := by
    intro m hm
    rw [hωdef] at hm
    exact exp_root_dvd hLne hm
  have hnρ : ‖(ρ : ℂ)‖ = ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρpos.le]
  have hcoef : ∀ k ∈ Finset.range L, ∀ l ∈ Finset.range L,
      ‖∑ i ∈ Finset.range L, ∑ j ∈ Finset.range (L - i),
        X.infinite word upper n π jQ ![i, j] q ζ' w * ((ρ : ℂ) * ω ^ k) ^ i *
          ((ρ : ℂ) * ω ^ l) ^ j‖ ≤ B := by
    intro k _ l _
    have hωk : ‖ω ^ k‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hωl : ‖ω ^ l‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hρk : ‖(ρ : ℂ) * ω ^ k‖ = ρ := by rw [norm_mul, hωk, mul_one, hnρ]
    have hρl : ‖(ρ : ℂ) * ω ^ l‖ = ρ := by rw [norm_mul, hωl, mul_one, hnρ]
    have hTζ : chargeTail (![(ρ : ℂ) * ω ^ k, (ρ : ℂ) * ω ^ l, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) =
        ζ' := by
      funext i
      fin_cases i <;> simp [chargeTail]
    have hmem : (![(ρ : ℂ) * ω ^ k, (ρ : ℂ) * ω ^ l, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈
        Metric.ball (0 : Fin 5 → ℂ) (X.radius / 2) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (show (0 : ℝ) < X.radius / 2 by linarith)]
      intro i
      fin_cases i
      · show ‖(ρ : ℂ) * ω ^ k‖ < X.radius / 2
        rw [hρk]
        linarith
      · show ‖(ρ : ℂ) * ω ^ l‖ < X.radius / 2
        rw [hρl]
        linarith
      · exact hζ'i 0
      · exact hζ'i 1
      · exact hζ'i 2
    have hT := htorus _ hmem
      (by show ‖(ρ : ℂ) * ω ^ k‖ ≤ ρ; rw [hρk])
      (by show ‖(ρ : ℂ) * ω ^ l‖ ≤ ρ; rw [hρl]) hTζ
    simp only [chargeProfileSum, hTζ, Matrix.cons_val_zero, Matrix.cons_val_one] at hT
    exact hT
  have hcoeff := root_coeff_le hLpos hpow hnorm hdvd
    (fun i j => X.infinite word upper n π jQ ![i, j] q ζ' w) hρpos (α₀ := α 0) (α₁ := α 1)
    (by omega) hcoef
  have hαv : (![α 0, α 1] : Fin 2 → ℕ) = α := by
    funext i
    fin_cases i <;> rfl
  have hc : X.infinite word upper n π jQ α q ζ' w =
      X.infinite word upper n π jQ ![α 0, α 1] q ζ' w := by
    rw [hαv]
  rw [le_div_iff₀ (pow_pos hρpos _), hc]
  exact hcoeff

end Hilbert16.AdditiveA
