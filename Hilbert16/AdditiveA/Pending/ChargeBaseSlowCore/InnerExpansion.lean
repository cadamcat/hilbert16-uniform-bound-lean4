import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-! # Optimal inner expansion of the fringe coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- Truncated Cauchy product: the sum over the total degrees `n < J` of the Cauchy products of
`A` and `B`, weighted by `x ^ n`, is the sum over the pairs `(i, j)` with `i + j < J`. -/
private theorem truncated_cauchy_sum (A B : ℕ → ℂ) (x : ℂ) (J : ℕ) :
    ∑ n ∈ Finset.range J, (∑ k ∈ Finset.range (n + 1), A k * B (n - k)) * x ^ n =
      ∑ p ∈ (Finset.range J ×ˢ Finset.range J).filter (fun p : ℕ × ℕ => p.1 + p.2 < J),
        A p.1 * x ^ p.1 * (B p.2 * x ^ p.2) := by
  have hmaps : ∀ p ∈ (Finset.range J ×ˢ Finset.range J).filter (fun p : ℕ × ℕ => p.1 + p.2 < J),
      (fun p : ℕ × ℕ => p.1 + p.2) p ∈ Finset.range J := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    exact hp.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_range] at hn
  have hfilt : (((Finset.range J ×ˢ Finset.range J).filter (fun p : ℕ × ℕ => p.1 + p.2 < J)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 = n)) = Finset.HasAntidiagonal.antidiagonal n := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  simp only [hfilt]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
  have hxn : x ^ n = x ^ k * x ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  dsimp only
  rw [hxn]
  ring

/-- `m! N⁻¹ᵐ ≤ (m / N)ᵐ`. -/
private theorem factorial_mul_inv_pow_le (N : ℝ) (hN : 0 < N) (m : ℕ) :
    (m.factorial : ℝ) * N⁻¹ ^ m ≤ ((m : ℝ) / N) ^ m := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 : (0 : ℝ) ≤ N⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr hN.le) m
  calc (m.factorial : ℝ) * N⁻¹ ^ m ≤ (m : ℝ) ^ m * N⁻¹ ^ m := mul_le_mul_of_nonneg_right h1 h2
    _ = ((m : ℝ) / N) ^ m := by rw [div_eq_mul_inv, mul_pow]

/-- One term of the optimal truncation: `g ^ k * k! N⁻¹ᵏ ≤ (1/2)ᵏ` when `k ≤ p N` and `8 g p ≤ 1`. -/
private theorem inner_term_le (g p N : ℝ) (hg : 0 ≤ g) (hp : 0 < p) (hN : 0 < N)
    (h8 : 8 * g * p ≤ 1) (k : ℕ) (hk : (k : ℝ) ≤ p * N) :
    g ^ k * ((k.factorial : ℝ) * N⁻¹ ^ k) ≤ (1 / 2) ^ k := by
  have hm : (k : ℝ) / N ≤ p := by
    rw [div_le_iff₀ hN]
    exact hk
  have hA := factorial_mul_inv_pow_le N hN k
  have hdiv : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN.le
  calc g ^ k * ((k.factorial : ℝ) * N⁻¹ ^ k) ≤ g ^ k * ((k : ℝ) / N) ^ k :=
        mul_le_mul_of_nonneg_left hA (pow_nonneg hg k)
    _ ≤ g ^ k * p ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiv hm k) (pow_nonneg hg k)
    _ = (g * p) ^ k := by rw [mul_pow]
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (mul_nonneg hg hp.le) (by linarith) k

/-- Pair bound for the cross terms: `i! j! g^i g^j N⁻¹ⁱ N⁻¹ʲ ≤ (1/4)^(i+j)` when `i + j ≤ 2 p N`
and `8 g p ≤ 1`. -/
private theorem pair_term_le (g p N : ℝ) (hg : 0 ≤ g) (hp : 0 < p) (hN : 0 < N)
    (h8 : 8 * g * p ≤ 1) (i j : ℕ) (hij : ((i + j : ℕ) : ℝ) ≤ 2 * p * N) :
    (i.factorial : ℝ) * (j.factorial : ℝ) * (g ^ i * g ^ j) * (N⁻¹ ^ i * N⁻¹ ^ j) ≤
      (1 / 4) ^ (i + j) := by
  have hfac : (i.factorial : ℝ) * (j.factorial : ℝ) ≤ ((i + j).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  have hm : ((i + j : ℕ) : ℝ) / N ≤ 2 * p := by
    rw [div_le_iff₀ hN]
    exact hij
  have hA := factorial_mul_inv_pow_le N hN (i + j)
  have hgpow : (0 : ℝ) ≤ g ^ (i + j) := pow_nonneg hg _
  have hNpow : (0 : ℝ) ≤ N⁻¹ ^ (i + j) := pow_nonneg (inv_nonneg.mpr hN.le) _
  have hdiv : (0 : ℝ) ≤ ((i + j : ℕ) : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN.le
  rw [show g ^ i * g ^ j = g ^ (i + j) by rw [pow_add],
    show N⁻¹ ^ i * N⁻¹ ^ j = N⁻¹ ^ (i + j) by rw [pow_add]]
  rw [show (i.factorial : ℝ) * (j.factorial : ℝ) * g ^ (i + j) * N⁻¹ ^ (i + j) =
    (i.factorial : ℝ) * (j.factorial : ℝ) * (g ^ (i + j) * N⁻¹ ^ (i + j)) by ring]
  calc (i.factorial : ℝ) * (j.factorial : ℝ) * (g ^ (i + j) * N⁻¹ ^ (i + j))
      ≤ ((i + j).factorial : ℝ) * (g ^ (i + j) * N⁻¹ ^ (i + j)) :=
        mul_le_mul_of_nonneg_right hfac (mul_nonneg hgpow hNpow)
    _ = g ^ (i + j) * (((i + j).factorial : ℝ) * N⁻¹ ^ (i + j)) := by ring
    _ ≤ g ^ (i + j) * (((i + j : ℕ) : ℝ) / N) ^ (i + j) :=
        mul_le_mul_of_nonneg_left hA hgpow
    _ = (g * (((i + j : ℕ) : ℝ) / N)) ^ (i + j) := by rw [mul_pow]
    _ ≤ (g * (2 * p)) ^ (i + j) :=
        pow_le_pow_left₀ (mul_nonneg hg hdiv) (mul_le_mul_of_nonneg_left hm hg) _
    _ ≤ (1 / 4) ^ (i + j) := pow_le_pow_left₀ (mul_nonneg hg (by linarith)) (by linarith) _

/-- `(1/2)^J ≤ exp (-(J/2))`. -/
private theorem half_pow_le_exp (J : ℕ) : (1 / 2 : ℝ) ^ J ≤ Real.exp (-((J : ℝ) / 2)) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (-((J : ℝ) / 2)) = (Real.exp (-(1 / 2))) ^ J := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h2]
  exact pow_le_pow_left₀ (by norm_num) h1 J

/-- Truncated product of two series, with cross terms of total degree at least `J` bounded. -/
private theorem cross_error_le (A B : ℕ → ℂ) (x : ℂ) (J : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hpair : ∀ i j : ℕ, i < J → j < J → J ≤ i + j →
      ‖A i * x ^ i * (B j * x ^ j)‖ ≤ C * ((1 / 2) ^ J * ((1 / 2) ^ i * (1 / 2) ^ j))) :
    ‖(∑ i ∈ Finset.range J, A i * x ^ i) * (∑ j ∈ Finset.range J, B j * x ^ j) -
      ∑ n ∈ Finset.range J, (∑ k ∈ Finset.range (n + 1), A k * B (n - k)) * x ^ n‖ ≤
      C * ((1 / 2) ^ J * 4) := by
  have hTC := truncated_cauchy_sum A B x J
  have h1 : (∑ i ∈ Finset.range J, A i * x ^ i) * (∑ j ∈ Finset.range J, B j * x ^ j) =
      ∑ p ∈ Finset.range J ×ˢ Finset.range J, A p.1 * x ^ p.1 * (B p.2 * x ^ p.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.range J ×ˢ Finset.range J)
    (fun p : ℕ × ℕ => p.1 + p.2 < J) (fun p : ℕ × ℕ => A p.1 * x ^ p.1 * (B p.2 * x ^ p.2))
  beta_reduce at h2
  rw [h1, hTC, ← h2, add_sub_cancel_left]
  calc _ ≤ ∑ p ∈ (Finset.range J ×ˢ Finset.range J).filter (fun p : ℕ × ℕ => ¬ (p.1 + p.2 < J)),
          ‖A p.1 * x ^ p.1 * (B p.2 * x ^ p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (Finset.range J ×ˢ Finset.range J).filter (fun p : ℕ × ℕ => ¬ (p.1 + p.2 < J)),
          C * ((1 / 2) ^ J * ((1 / 2) ^ p.1 * (1 / 2) ^ p.2)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact hpair p.1 p.2 hp.1.1 hp.1.2 (by omega)
    _ ≤ ∑ p ∈ Finset.range J ×ˢ Finset.range J,
          C * ((1 / 2) ^ J * ((1 / 2) ^ p.1 * (1 / 2) ^ p.2)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p _ _
        exact mul_nonneg hC (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity)))
    _ = C * ((1 / 2) ^ J * ((∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i) *
          (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ C * ((1 / 2) ^ J * (2 * 2)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (sum_geometric_two_le J) (sum_geometric_two_le J)
          (Finset.sum_nonneg (fun i _ => by positivity)) (by norm_num)
    _ = C * ((1 / 2) ^ J * 4) := by norm_num

/-- The canonical formal coefficients reconstruct the formal product on the small polydisc. -/
private theorem chargeSeries_formalCoeff_eq (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F)
    (hr : 0 < r) (jQ jq : ℕ) {ζ : Fin 5 → ℂ} (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r))
    {w : ComplexSpace a} (hw : w ∈ room) :
    chargeSeries (fun κ => Φ.formalCoeff jQ jq κ w) ζ = Φ.formalProduct jQ jq (ζ, w) := by
  have hFR := Φ.formalRadius_gt
  set ρ : ℝ := (2 * r + Φ.formalRadius) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have h2r : 2 * r < ρ := by rw [hρdef]; linarith
  have hρF : ρ < Φ.formalRadius := by rw [hρdef]; linarith
  have hζn : ‖ζ‖ < 2 * r := mem_ball_zero_iff.mp hζ
  have hζt : ∀ t, ‖ζ t‖ < ρ := fun t =>
    lt_of_le_of_lt (norm_le_pi_norm ζ t) (lt_trans hζn h2r)
  have hf : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 5 → ℂ) t‖ ≤ ρ) →
        AnalyticAt ℂ (Φ.formalProduct jQ jq) y := by
    intro y hy2 hy1
    have hnorm : ‖y.1‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg hρ0.le).2 (fun t => ?_)
      simpa using hy1 t
    have hyF : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius := by
      rw [mem_ball_zero_iff]
      linarith
    have hyw : y.2 ∈ room := hy2 ▸ hw
    have hA : ∀ k, AnalyticAt ℂ (fun y : (Fin 5 → ℂ) × ComplexSpace a =>
        Φ.outerFormal jQ k y.1 y.2) y := by
      intro k
      exact (Φ.outerFormal_analytic jQ k) (y.1, y.2) ⟨hyF, hyw⟩
    have hB : ∀ k, AnalyticAt ℂ (fun y : (Fin 5 → ℂ) × ComplexSpace a =>
        Φ.innerFormal k (y.1 0) y.2) y := by
      intro k
      have h0 : ‖y.1 0‖ < Φ.formalRadius :=
        lt_of_le_of_lt (norm_le_pi_norm y.1 0) (lt_of_le_of_lt hnorm hρF)
      have hin : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => Φ.innerFormal k p.1 p.2)
          (y.1 0, y.2) :=
        (Φ.innerFormal_analytic k) (y.1 0, y.2) ⟨by rw [mem_ball_zero_iff]; exact h0, hyw⟩
      have hmap : AnalyticAt ℂ (fun y : (Fin 5 → ℂ) × ComplexSpace a => (y.1 0, y.2)) y :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt y.1 |>.comp
          analyticAt_fst).prod analyticAt_snd
      exact AnalyticAt.comp (f := fun y : (Fin 5 → ℂ) × ComplexSpace a => (y.1 0, y.2))
        (x := y) hin hmap
    have hsum : AnalyticAt ℂ (fun y : (Fin 5 → ℂ) × ComplexSpace a =>
        ∑ k ∈ Finset.range (jq + 1), Φ.outerFormal jQ k y.1 y.2 *
          Φ.innerFormal (jq - k) (y.1 0) y.2) y :=
      Finset.analyticAt_fun_sum (Finset.range (jq + 1))
        (f := fun k (z : (Fin 5 → ℂ) × ComplexSpace a) =>
          Φ.outerFormal jQ k z.1 z.2 * Φ.innerFormal (jq - k) (z.1 0) z.2)
        (fun k _ => (hA k).mul (hB (jq - k)))
    unfold SlowChargeFactors.formalProduct
    exact hsum
  have hH := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc (f := Φ.formalProduct jQ jq)
    (c := (0, w)) hρ0 hf hζt
  have hH' := hH.tsum_eq
  simp only [zero_add] at hH'
  unfold chargeSeries chargeMonomial formalCoeff
  exact hH'

/-- The fringe coefficient of `Q⁻¹ ^ jQ` is its optimal `q⁻¹` expansion with the canonical formal
coefficients, up to `e^{-decay ‖q‖}`.
Proof sketch: (1) for `ζ ∈ ball 0 (2 r)`, `chargeSeries (formalCoeff jQ jq · w) ζ = formalProduct jQ jq (ζ, w)`
(`OneRateLayers.hasSum_smallTaylorCoeff_polydisc` at `c = (0, w)`, `ρ ∈ (2 r, formalRadius)`;
`chargeMonomial ζ κ = ∏ t, ζ t ^ κ t`). (2) Write `outer = O_J + E_O`, `inner = I_J + E_I` with the
truncations of `Φ.outer_formal`, `Φ.inner_formal` (`‖E_O‖ ≤ C g^{jQ+1} jQ! e^{-c‖q‖}`, `‖E_I‖ ≤ C e^{-c‖q‖}`).
(3) `O_J · I_J = ∑_{jq<J} formalProduct jQ jq q⁻¹^jq + ∑_{k,k'<J, k+k' ≥ J}`; with `‖q⁻¹‖ ≤ 1/‖q‖`,
`m! ‖q‖^{-m} ≤ (m/‖q‖)^m ≤ (2 p)^m` for `m ≤ 2 J ≤ 2 p ‖q‖`, the cross sum is `≤ C g^{jQ+2} jQ! 2^{-J}` once
`8 g p ≤ 1`, and `J ≥ p ‖q‖ / 2`. Also `‖O_J‖ ≤ 2 g^{jQ+1} jQ!`. `proportion₀ := min` of the two given
ones and `1 / (8 g)`; `G := g ^ 2`; `1 ≤ ‖q‖` from `1 ≤ θ₀ < q.re`.
Source: `06-additive.tex:773–779,1279–1365`. -/
theorem exists_fringeCoeff_innerFormal (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) :
    ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ζ ∈ Metric.ball 0 (2 * r) →
        w ∈ room → ‖ζ 0‖ ^ d * R < 128 * ‖q‖ →
          ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖Φ.fringeCoeff jQ R q ζ w -
              ∑ jq ∈ Finset.range J,
                chargeSeries (fun κ => Φ.formalCoeff jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  obtain ⟨pO, hpO, hOf⟩ := Φ.outer_formal
  obtain ⟨pI, hpI, hIf⟩ := Φ.inner_formal
  have hg1 : 1 ≤ Φ.gevrey := Φ.one_le_gevrey
  have hFR : 4 * r < Φ.formalRadius := Φ.formalRadius_gt
  set g := Φ.gevrey with hgdef
  have hg0 : 0 ≤ g := by linarith
  have hgpos : 0 < g := by linarith
  have hinv8 : 0 < 1 / (8 * g) := div_pos one_pos (by linarith)
  refine ⟨g ^ 2, min pO (min pI (1 / (8 * g))), pow_pos hgpos 2,
    lt_min hpO (lt_min hpI hinv8), ?_⟩
  intro p hp hple
  have hpO' : p ≤ pO := le_trans hple (min_le_left _ _)
  have hpI' : p ≤ pI := le_trans hple (le_trans (min_le_right _ _) (min_le_left _ _))
  have hp8 : p ≤ 1 / (8 * g) := le_trans hple (le_trans (min_le_right _ _) (min_le_right _ _))
  have h8 : 8 * g * p ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hp8
    linarith
  obtain ⟨decO, CO, hdO, hCO, hO⟩ := hOf p hp hpO'
  obtain ⟨decI, CI, hdI, hCI, hI⟩ := hIf p hp hpI'
  have hδO : min decO (min decI (p / 4)) ≤ decO := min_le_left _ _
  have hδI : min decO (min decI (p / 4)) ≤ decI := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδp : min decO (min decI (p / 4)) ≤ p / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδpos : 0 < min decO (min decI (p / 4)) := lt_min hdO (lt_min hdI (by linarith))
  refine ⟨min decO (min decI (p / 4)), CO * g + 2 * CI + 4 * g, hδpos, ?_, ?_⟩
  · have := mul_pos hCO hgpos
    linarith
  intro jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2
  have hN0 : 0 ≤ ‖q‖ := norm_nonneg q
  set N := ‖q‖ with hNdef
  have hNJ : 0 < J → 0 < N := by
    intro hJ
    have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hx : ‖q⁻¹‖ = N⁻¹ := norm_inv q
  have hinvN : (0 : ℝ) ≤ N⁻¹ := inv_nonneg.mpr hN0
  have hK0 : (0 : ℝ) ≤ (jQ.factorial : ℝ) := Nat.cast_nonneg _
  have hGnn : (0 : ℝ) ≤ (g ^ 2) ^ (jQ + 1) := pow_nonneg (pow_nonneg hg0 2) _
  have hζn : ‖ζ‖ < 2 * r := mem_ball_zero_iff.mp hζ
  have hζF : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius :=
    mem_ball_zero_iff.mpr (by linarith)
  have hζ0 : ‖ζ 0‖ < 2 * r := lt_of_le_of_lt (norm_le_pi_norm ζ 0) hζn
  have hζ0F : ‖ζ 0‖ < Φ.formalRadius := lt_of_le_of_lt (norm_le_pi_norm ζ 0) (by linarith)
  have hOerr := hO jQ q ζ w hq hζ hw J hJ1 hJ2
  have hIerr := hI R q (ζ 0) w hq hqR hζ0 hw hcap J hJ1 hJ2
  have hIb : ‖Φ.inner R q (ζ 0) w‖ ≤ g := Φ.inner_bound R q (ζ 0) w hq hqR hζ0 hw hcap
  have hSform : ∑ jq ∈ Finset.range J, chargeSeries (fun κ => Φ.formalCoeff jQ jq κ w) ζ * q⁻¹ ^ jq =
      ∑ n ∈ Finset.range J, (∑ k ∈ Finset.range (n + 1), Φ.outerFormal jQ k ζ w *
        Φ.innerFormal (n - k) (ζ 0) w) * q⁻¹ ^ n := by
    apply Finset.sum_congr rfl
    intro n _
    rw [chargeSeries_formalCoeff_eq Φ hr jQ n hζ hw]
    rfl
  -- cross terms
  have hpairmain : ∀ i j : ℕ, i < J → j < J → J ≤ i + j →
      ‖Φ.outerFormal jQ i ζ w * q⁻¹ ^ i * (Φ.innerFormal j (ζ 0) w * q⁻¹ ^ j)‖ ≤
        (g ^ (jQ + 2) * (jQ.factorial : ℝ)) * ((1 / 2) ^ J * ((1 / 2) ^ i * (1 / 2) ^ j)) := by
    intro i j hi hj hJij
    have hNi : 0 < N := hNJ (by omega)
    have hOi := Φ.outerFormal_bound jQ i ζ w hζF hw
    have hBj := Φ.innerFormal_bound j (ζ 0) w hζ0F hw
    have hij : ((i + j : ℕ) : ℝ) ≤ 2 * p * N := by
      have h2 : ((i + j : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by
        exact_mod_cast (by omega : i + j ≤ 2 * J)
      linarith
    have hpp := pair_term_le g p N hg0 hp hNi h8 i j hij
    have hnorm : ‖Φ.outerFormal jQ i ζ w * q⁻¹ ^ i * (Φ.innerFormal j (ζ 0) w * q⁻¹ ^ j)‖ ≤
        (g ^ (jQ + 2) * (jQ.factorial : ℝ)) * ((i.factorial : ℝ) * (j.factorial : ℝ) *
          (g ^ i * g ^ j) * (N⁻¹ ^ i * N⁻¹ ^ j)) := by
      simp only [norm_mul, norm_pow, hx]
      have h1 : ‖Φ.outerFormal jQ i ζ w‖ * N⁻¹ ^ i ≤
          (g ^ (jQ + i + 1) * (jQ.factorial : ℝ) * (i.factorial : ℝ)) * N⁻¹ ^ i :=
        mul_le_mul_of_nonneg_right hOi (pow_nonneg hinvN _)
      have h2 : ‖Φ.innerFormal j (ζ 0) w‖ * N⁻¹ ^ j ≤
          (g ^ (j + 1) * (j.factorial : ℝ)) * N⁻¹ ^ j :=
        mul_le_mul_of_nonneg_right hBj (pow_nonneg hinvN _)
      have hnn2 : 0 ≤ (g ^ (jQ + i + 1) * (jQ.factorial : ℝ) * (i.factorial : ℝ)) * N⁻¹ ^ i :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hg0 _) hK0) (Nat.cast_nonneg _))
          (pow_nonneg hinvN _)
      have h3 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (pow_nonneg hinvN _)) hnn2
      exact h3.trans_eq (by ring)
    have hq4 : ((1 : ℝ) / 4) ^ (i + j) ≤ (1 / 2) ^ J * ((1 / 2) ^ i * (1 / 2) ^ j) := by
      rw [← pow_add]
      have e : ((1 : ℝ) / 4) ^ (i + j) = (1 / 2) ^ (i + j) * (1 / 2) ^ (i + j) := by
        rw [← mul_pow]
        norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJij)
        (by positivity)
    have hC0 : 0 ≤ g ^ (jQ + 2) * (jQ.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hg0 _) hK0
    exact hnorm.trans (mul_le_mul_of_nonneg_left (hpp.trans hq4) hC0)
  have hT3 := cross_error_le (fun k => Φ.outerFormal jQ k ζ w)
    (fun k => Φ.innerFormal k (ζ 0) w) q⁻¹ J (g ^ (jQ + 2) * (jQ.factorial : ℝ))
    (mul_nonneg (pow_nonneg hg0 _) hK0) hpairmain
  -- the outer truncation
  have hOJb : ‖∑ k ∈ Finset.range J, Φ.outerFormal jQ k ζ w * q⁻¹ ^ k‖ ≤
      2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range J, ‖Φ.outerFormal jQ k ζ w * q⁻¹ ^ k‖ ≤
        g ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hkJ : (k : ℝ) ≤ p * N := by
        have hk' : (k : ℝ) ≤ (J : ℝ) := by exact_mod_cast hk.le
        linarith
      have hNk : 0 < N := hNJ (by omega)
      have hA := Φ.outerFormal_bound jQ k ζ w hζF hw
      rw [norm_mul, norm_pow, hx]
      have hkey := inner_term_le g p N hg0 hp hNk h8 k hkJ
      calc ‖Φ.outerFormal jQ k ζ w‖ * N⁻¹ ^ k ≤
            (g ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) * N⁻¹ ^ k :=
            mul_le_mul_of_nonneg_right hA (pow_nonneg hinvN _)
        _ = g ^ (jQ + 1) * (jQ.factorial : ℝ) * (g ^ k * ((k.factorial : ℝ) * N⁻¹ ^ k)) := by
            ring
        _ ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ k :=
            mul_le_mul_of_nonneg_left hkey (mul_nonneg (pow_nonneg hg0 _) hK0)
    calc ∑ k ∈ Finset.range J, ‖Φ.outerFormal jQ k ζ w * q⁻¹ ^ k‖
        ≤ ∑ k ∈ Finset.range J, g ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / 2) ^ k :=
          Finset.sum_le_sum hterm
      _ = g ^ (jQ + 1) * (jQ.factorial : ℝ) * ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ g ^ (jQ + 1) * (jQ.factorial : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (mul_nonneg (pow_nonneg hg0 _) hK0)
      _ = 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) := by ring
  -- exponential comparisons
  have hδN : ∀ x : ℝ, min decO (min decI (p / 4)) ≤ x → min decO (min decI (p / 4)) * N ≤ x * N :=
    fun x hx => mul_le_mul_of_nonneg_right hx hN0
  have hE1 : Real.exp (-(decO * N)) ≤ Real.exp (-(min decO (min decI (p / 4)) * N)) :=
    Real.exp_le_exp.mpr (by linarith [hδN decO hδO])
  have hE2 : Real.exp (-(decI * N)) ≤ Real.exp (-(min decO (min decI (p / 4)) * N)) :=
    Real.exp_le_exp.mpr (by linarith [hδN decI hδI])
  have hE3 : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(min decO (min decI (p / 4)) * N)) :=
    le_trans (half_pow_le_exp J) (Real.exp_le_exp.mpr (by linarith [hδN (p / 4) hδp]))
  have hgG : g ^ (jQ + 1) ≤ (g ^ 2) ^ (jQ + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg1 (by omega)
  have hgG2 : g ^ (jQ + 2) ≤ g * (g ^ 2) ^ (jQ + 1) := by
    have e : g ^ (jQ + 2) = g * g ^ (jQ + 1) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hgG hg0
  -- assemble the three pieces
  rw [hSform]
  show ‖Φ.outer jQ q ζ w * Φ.inner R q (ζ 0) w -
      ∑ n ∈ Finset.range J, (∑ k ∈ Finset.range (n + 1), Φ.outerFormal jQ k ζ w *
        Φ.innerFormal (n - k) (ζ 0) w) * q⁻¹ ^ n‖ ≤ _
  set OO := Φ.outer jQ q ζ w with hOOd
  set II := Φ.inner R q (ζ 0) w with hIId
  set OJ := ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ζ w * q⁻¹ ^ k with hOJd
  set IJ := ∑ k ∈ Finset.range J, Φ.innerFormal k (ζ 0) w * q⁻¹ ^ k with hIJd
  set SS := ∑ n ∈ Finset.range J, (∑ k ∈ Finset.range (n + 1), Φ.outerFormal jQ k ζ w *
    Φ.innerFormal (n - k) (ζ 0) w) * q⁻¹ ^ n with hSSd
  set δ := min decO (min decI (p / 4)) with hδd
  have hdec : OO * II - SS = (OO - OJ) * II + OJ * (II - IJ) + (OJ * IJ - SS) := by ring
  rw [hdec]
  have htri := norm_add_le ((OO - OJ) * II + OJ * (II - IJ)) (OJ * IJ - SS)
  have htri2 := norm_add_le ((OO - OJ) * II) (OJ * (II - IJ))
  have hT1 : ‖(OO - OJ) * II‖ ≤
      CO * g ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decO * N)) * g := by
    rw [norm_mul]
    exact mul_le_mul hOerr hIb (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hCO.le (pow_nonneg hg0 _)) hK0) (Real.exp_pos _).le)
  have hT2 : ‖OJ * (II - IJ)‖ ≤
      2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (CI * Real.exp (-(decI * N))) := by
    rw [norm_mul]
    exact mul_le_mul hOJb hIerr (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hg0 _) hK0))
  have hT3' : ‖OJ * IJ - SS‖ ≤ g ^ (jQ + 2) * (jQ.factorial : ℝ) * ((1 / 2) ^ J * 4) := hT3
  have a1 : CO * g ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decO * N)) ≤
      CO * (g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(δ * N)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgG hCO.le) hK0) hE1
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg hCO.le hGnn) hK0)
  have a2 : 2 * (g ^ (jQ + 1) * (jQ.factorial : ℝ)) * (CI * Real.exp (-(decI * N))) ≤
      2 * ((g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ)) * (CI * Real.exp (-(δ * N))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgG hK0) (by norm_num))
      (mul_le_mul_of_nonneg_left hE2 hCI.le) (mul_nonneg hCI.le (Real.exp_pos _).le)
      (mul_nonneg (by norm_num) (mul_nonneg hGnn hK0))
  have a3 : g ^ (jQ + 2) * (jQ.factorial : ℝ) * ((1 / 2) ^ J * 4) ≤
      g * (g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ) * (Real.exp (-(δ * N)) * 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hgG2 hK0) (mul_le_mul_of_nonneg_right hE3 (by norm_num))
      (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
      (mul_nonneg (mul_nonneg hg0 hGnn) hK0)
  have hT1' := mul_le_mul_of_nonneg_right a1 hg0
  have hsum : CO * (g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(δ * N)) * g +
      2 * ((g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ)) * (CI * Real.exp (-(δ * N))) +
      g * (g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ) * (Real.exp (-(δ * N)) * 4) =
      (CO * g + 2 * CI + 4 * g) * (g ^ 2) ^ (jQ + 1) * (jQ.factorial : ℝ) *
        Real.exp (-(δ * N)) := by ring
  linarith [htri, htri2, hT1, hT2, hT3', hT1', a2, a3, hsum]

end SlowChargeFactors

end Hilbert16.AdditiveA
