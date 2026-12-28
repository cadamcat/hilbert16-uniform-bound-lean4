import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.MixedLayers.CarlemanBasic
/-!
# Uniqueness for the Carleman system with geometric bounds
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory
open Filter
open scoped Topology Filter

private theorem integral_rate_primitive_pow {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (n : ℕ) :
    ∫ s in (0 : ℝ)..t, ℓ s * (∫ u in (0 : ℝ)..s, ℓ u) ^ n / (n.factorial : ℝ) =
      (∫ u in (0 : ℝ)..t, ℓ u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let L : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, ℓ u
  have hℓint : IntegrableOn ℓ (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hℓ.integrableOn_Icc
  have hLcont : ContinuousOn L (Icc (0 : ℝ) 1) := by
    simpa [L, uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hℓint
  have hℓopen : ContinuousOn ℓ (Ioo (0 : ℝ) 1) := hℓ.mono Ioo_subset_Icc_self
  have hFcont : ContinuousOn (fun x => L x ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Icc (0 : ℝ) t) := by
    have hLc := hLcont.mono (Icc_subset_Icc le_rfl ht.2)
    convert (hLc.pow (n + 1)).div_const ((n + 1).factorial : ℝ) using 1
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun x => L x ^ (n + 1) / ((n + 1).factorial : ℝ))
        (ℓ x * L x ^ n / (n.factorial : ℝ)) x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hct : ContinuousAt ℓ x := hℓopen.continuousAt (Ioo_mem_nhds hx01.1 hx01.2)
    have hInt : IntervalIntegrable ℓ volume 0 x :=
      ContinuousOn.intervalIntegrable_of_Icc hx.1.le
        (hℓ.mono (Icc_subset_Icc le_rfl hx01.2.le))
    have hmeas : StronglyMeasurableAtFilter ℓ (𝓝 x) volume :=
      hℓopen.stronglyMeasurableAtFilter isOpen_Ioo x hx01
    have hLd : HasDerivAt L (ℓ x) x := by
      simpa [L] using intervalIntegral.integral_hasDerivAt_right hInt hmeas hct
    have hpower : ∀ m : ℕ,
        HasDerivAt (fun y => L y ^ m) ((m : ℝ) * L x ^ m.pred * ℓ x) x := by
      intro m
      induction m with
      | zero => simpa using (hasDerivAt_const x (1 : ℝ))
      | succ m ih =>
          have hm := ih.mul hLd
          convert hm using 1
          · funext y
            rfl
          · cases m with
            | zero => simp
            | succ m =>
                simp [Nat.cast_succ, pow_succ, mul_comm, mul_left_comm]
                ring
    have hpow := (hpower (n + 1)).div_const ((n + 1).factorial : ℝ)
    convert hpow using 1
    rw [Nat.factorial_succ]
    push_cast
    simp only [Nat.pred_succ]
    field_simp [Nat.factorial_ne_zero]
  have hint : IntervalIntegrable (fun s => ℓ s * L s ^ n / (n.factorial : ℝ)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    exact ((hℓ.mono (Icc_subset_Icc le_rfl ht.2)).mul
      ((hLcont.mono (Icc_subset_Icc le_rfl ht.2)).pow n)).div_const (n.factorial : ℝ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := (0 : ℝ)) (b := t) ht.1 hFcont hderiv hint
  simpa [L, Nat.factorial_ne_zero] using hFTC

private theorem radius_step_power_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) :
    ((k : ℝ) + 1) * a ^ k * (b - a) ≤ b ^ (k + 1) - a ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdiff : 0 ≤ b ^ (k + 1) - a ^ (k + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)
      calc
        (((k + 1 : ℕ) : ℝ) + 1) * a ^ (k + 1) * (b - a) =
            (((k : ℝ) + 1) * a ^ k * (b - a)) * a + a ^ (k + 1) * (b - a) := by
          rw [pow_succ]
          push_cast
          ring
        _ ≤ (b ^ (k + 1) - a ^ (k + 1)) * a + a ^ (k + 1) * (b - a) := by
          exact add_le_add (mul_le_mul_of_nonneg_right ih ha) le_rfl
        _ ≤ (b ^ (k + 1) - a ^ (k + 1)) * b + a ^ (k + 1) * (b - a) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hab hdiff) le_rfl
        _ = b ^ (k + 2) - a ^ (k + 2) := by
          rw [pow_succ b, pow_succ a]
          ring

private theorem radius_step_absorb {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hC : 0 ≤ C) (hstep : C * (b - a) = 1) (k : ℕ) :
    ((k : ℝ) + 1) * a ^ k ≤ C * b ^ (k + 1) := by
  have hgap := radius_step_power_gap ha hab k
  have hgap' : ((k : ℝ) + 1) * a ^ k * (b - a) ≤ b ^ (k + 1) := by
    nlinarith [hgap, pow_nonneg ha (k + 1)]
  calc
    ((k : ℝ) + 1) * a ^ k = (((k : ℝ) + 1) * a ^ k) * (C * (b - a)) := by
      rw [hstep, mul_one]
    _ = C * (((k : ℝ) + 1) * a ^ k * (b - a)) := by ring
    _ ≤ C * b ^ (k + 1) := mul_le_mul_of_nonneg_left hgap' hC

/- Proof sketch. `0 ≤ ℓ` on `[0,1]` (from `hq`); put `Λ t = ∫ s in 0..t, ℓ s`, monotone on
`[0,1]`, `Λ t ≤ Λ 1`, `Λ' = ℓ` on `(0,1)`. Put `δ = ρ' - ρ`. Fix `N ≥ 1` and radii
`ρₙ = ρ + n δ / N`. Claim, by induction on `n ≤ N`: for all `k` and `t ∈ [0,1]`,
`‖Δ k t‖ ≤ M * (N / δ) ^ n * Λ t ^ n / n! * ρₙ ^ k`.
`n = 0` is `hb`. Step: `k = 0` by `h0`. For `k + 1`, by `heq` and
`intervalIntegral.norm_integral_le_of_norm_le` (propagator norm `≤ 1` as `ω ≥ 0`, `s ≤ t`),
`‖Δ (k+1) t‖ ≤ ∫ s in 0..t, (k+1) ∑' e, ‖rate e s‖ ‖Δ (k + arity e) s‖`
`≤ (k+1) ρₙ^k M (N/δ)^n ∫ s in 0..t, ℓ s Λ s^n / n!` (inductive bound, `ρₙ ≤ ρ'`,
`norm_tsum_le_tsum_norm`, `hq`) `= (k+1) ρₙ^k M (N/δ)^n Λ t^(n+1)/(n+1)!` (FTC for
`Λ^(n+1)`). Finally `(k+1) ρₙ^k ≤ ρₙ₊₁^(k+1) / (ρₙ₊₁ - ρₙ) = ρₙ₊₁^(k+1) N / δ` (mean value:
`(k+1) a^k (b - a) ≤ b^(k+1) - a^(k+1)` for `0 ≤ a ≤ b`, e.g. `Commute.geom_sum₂_mul`).
At `n = N`: `‖Δ k t‖ ≤ M ρ'^k (N Λ 1 / δ)^N / N! ≤ M ρ'^k (exp 1 * Λ 1 / δ)^N`
(`N^N / N! ≤ exp N`, `Real.pow_div_factorial_le_exp`). The ratio is `< 1` by `hsmall`, so the
bound tends to `0` as `N → ∞` (`tendsto_pow_atTop_nhds_zero_of_lt_one`); hence `Δ k t = 0`. -/
/-- A solution of the homogeneous Carleman system on `[0,1]` with geometric bounds
`M ρ ^ k` vanishes, when the rates are integrably small at a larger radius `ρ'`. -/
theorem carleman_difference_eq_zero {ι : Type} (arity : ι → ℕ) (rate : ι → ℝ → ℂ) {ω : ℝ}
    (hω : 0 ≤ ω) (Δ : ℕ → ℝ → ℂ) {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1))
    {ρ ρ' M : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (hq : RateBound arity rate ℓ ρ')
    (hsmall : Real.exp 1 * ∫ s in (0 : ℝ)..1, ℓ s < ρ' - ρ)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, Δ 0 t = 0)
    (hb : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖Δ k t‖ ≤ M * ρ ^ k)
    (heq : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, Δ (k + 1) t =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(((k : ℝ) + 1) * ω * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, rate e s * Δ (k + arity e) s)) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, Δ k t = 0 := by
  have hρ' : 0 < ρ' := lt_trans hρ hρρ'
  have hℓ_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ s := by
    intro s hs
    have hterms : ∀ e, 0 ≤ ‖rate e s‖ * ρ' ^ arity e := fun e =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hρ'.le _)
    exact (tsum_nonneg hterms).trans (hq s hs).2
  have hM : 0 ≤ M := by
    have h := hb 0 0 (by norm_num)
    rw [h0 0 (by norm_num)] at h
    simpa using h
  let Λ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ℓ s
  have hΛ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Λ t := by
    intro t ht
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact hℓ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
  have hΛ_cont : ContinuousOn Λ (Icc (0 : ℝ) 1) := by
    simpa [Λ, uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn ℓ (uIcc (0 : ℝ) 1) from by
          rw [uIcc_of_le zero_le_one]
          exact hℓ.integrableOn_Icc)
  have hΛ_le : ∀ t ∈ Icc (0 : ℝ) 1, Λ t ≤ Λ 1 := by
    intro t ht
    have hInt0t : IntervalIntegrable ℓ volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 (hℓ.mono (Icc_subset_Icc le_rfl ht.2))
    have hIntt1 : IntervalIntegrable ℓ volume t 1 :=
      ContinuousOn.intervalIntegrable_of_Icc ht.2 (hℓ.mono (Icc_subset_Icc ht.1 le_rfl))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt0t hIntt1
    have htail : 0 ≤ ∫ s in t..1, ℓ s := by
      apply intervalIntegral.integral_nonneg ht.2
      intro s hs
      exact hℓ_nonneg s ⟨ht.1.trans hs.1, hs.2⟩
    dsimp [Λ] at hsplit ⊢
    linarith
  have hδpos : 0 < ρ' - ρ := sub_pos.mpr hρρ'
  let δ : ℝ := ρ' - ρ
  let q : ℝ := Real.exp 1 * Λ 1 / δ
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (Real.exp_pos 1).le (hΛ_nonneg 1 (by norm_num))) hδpos.le
  have hq_lt : q < 1 := by
    apply (div_lt_one hδpos).2
    simpa [δ, Λ] using hsmall
  have hq_tendsto : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt
  intro k t ht
  have hNbound : ∀ N : ℕ, 0 < N →
      ‖Δ k t‖ ≤ M * ρ' ^ k * q ^ N := by
    intro N hN
    let ε : ℝ := δ / (N : ℝ)
    let C : ℝ := (N : ℝ) / δ
    let R : ℕ → ℝ := fun n => ρ + (n : ℝ) * ε
    have hεpos : 0 < ε := by
      dsimp [ε, δ]
      exact div_pos hδpos (by exact_mod_cast hN)
    have hCpos : 0 < C := by
      dsimp [C]
      exact div_pos (by exact_mod_cast hN) hδpos
    have hCε : C * ε = 1 := by
      dsimp [C, ε, δ]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hδ0 : ρ' - ρ ≠ 0 := sub_ne_zero.mpr hρρ'.ne'
      field_simp [hN0, hδ0]
    have hNε : (N : ℝ) * ε = δ := by
      dsimp [ε]
      field_simp [(by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)]
    have hRpos : ∀ n, 0 < R n := by
      intro n
      dsimp [R]
      positivity
    have hRle : ∀ n, n ≤ N → R n ≤ ρ' := by
      intro n hn
      have hnreal : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have hscale := mul_le_mul_of_nonneg_right hnreal hεpos.le
      calc
        R n = (n : ℝ) * ε + ρ := by dsimp [R]; ring
        _ ≤ (N : ℝ) * ε + ρ := add_le_add_left hscale ρ
        _ = ρ + δ := by rw [hNε]; ring
        _ = ρ' := by dsimp [δ]; ring
    have hRend : R N = ρ' := by
      calc
        R N = ρ + (N : ℝ) * ε := rfl
        _ = ρ + δ := by rw [hNε]
        _ = ρ' := by dsimp [δ]; ring
    have hRstep : ∀ n, R (n + 1) - R n = ε := by
      intro n
      simp [R, Nat.cast_add, Nat.cast_one]
      ring
    have hIter : ∀ n, n ≤ N → ∀ j : ℕ, ∀ u ∈ Icc (0 : ℝ) 1,
        ‖Δ j u‖ ≤ M * C ^ n * Λ u ^ n / (n.factorial : ℝ) * R n ^ j := by
      intro n
      induction n with
      | zero =>
          intro hn j u hu
          simpa [R, Λ] using hb j u hu
      | succ n ih =>
          intro hn j u hu
          have hn' : n ≤ N := Nat.le_of_succ_le hn
          cases j with
          | zero =>
              have hΛu : 0 ≤ Λ u := hΛ_nonneg u hu
              have hnonneg : 0 ≤
                  M * C ^ (n + 1) * Λ u ^ (n + 1) / ((n + 1).factorial : ℝ) *
                    R (n + 1) ^ 0 := by positivity
              simpa [h0 u hu] using hnonneg
          | succ j =>
              let B : ℝ := M * C ^ n * R n ^ j
              let K : ℝ := ((j : ℝ) + 1) * B
              have hB : 0 ≤ B := by dsimp [B]; positivity
              have hK : 0 ≤ K := by dsimp [K]; positivity
              have hRle' : R n ≤ ρ' := hRle n hn'
              have hterm : ∀ s ∈ Ioc (0 : ℝ) u, ∀ e,
                  ‖rate e s * Δ (j + arity e) s‖ ≤
                    (M * C ^ n * Λ s ^ n / (n.factorial : ℝ) * R n ^ j) *
                      (‖rate e s‖ * ρ' ^ arity e) := by
                intro s hs e
                have hs01 : s ∈ Icc (0 : ℝ) 1 :=
                  ⟨hs.1.le, hs.2.trans hu.2⟩
                have hIH := ih hn' (j + arity e) s hs01
                have hΛs : 0 ≤ Λ s := hΛ_nonneg s hs01
                have hA : 0 ≤ M * C ^ n * Λ s ^ n / (n.factorial : ℝ) * R n ^ j := by
                  positivity
                calc
                  ‖rate e s * Δ (j + arity e) s‖ =
                      ‖rate e s‖ * ‖Δ (j + arity e) s‖ := norm_mul _ _
                  _ ≤ ‖rate e s‖ *
                      (M * C ^ n * Λ s ^ n / (n.factorial : ℝ) * R n ^ (j + arity e)) :=
                        mul_le_mul_of_nonneg_left hIH (norm_nonneg _)
                  _ = (M * C ^ n * Λ s ^ n / (n.factorial : ℝ) * R n ^ j) *
                        (‖rate e s‖ * R n ^ arity e) := by
                        rw [pow_add]
                        ring
                  _ ≤ (M * C ^ n * Λ s ^ n / (n.factorial : ℝ) * R n ^ j) *
                        (‖rate e s‖ * ρ' ^ arity e) := by
                        apply mul_le_mul_of_nonneg_left _ hA
                        exact mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (hRpos n).le hRle' _) (norm_nonneg _)
              have hsumAt : ∀ s ∈ Ioc (0 : ℝ) u,
                  ‖∑' e, rate e s * Δ (j + arity e) s‖ ≤
                    B * (Λ s ^ n / (n.factorial : ℝ) * ℓ s) := by
                intro s hs
                have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hu.2⟩
                have hrate := hq s hs01
                have hΛs : 0 ≤ Λ s := hΛ_nonneg s hs01
                let A : ℝ := M * C ^ n * Λ s ^ n / (n.factorial : ℝ) * R n ^ j
                have hAnonneg : 0 ≤ A := by dsimp [A]; positivity
                have hterms : Summable (fun e => rate e s * Δ (j + arity e) s) :=
                  Summable.of_norm_bounded (Summable.mul_left A hrate.1) (fun e => by
                    simpa [A] using hterm s hs e)
                have hsum : ‖∑' e, rate e s * Δ (j + arity e) s‖ ≤ A * ℓ s := by
                  calc
                    _ ≤ ∑' e, ‖rate e s * Δ (j + arity e) s‖ :=
                      norm_tsum_le_tsum_norm hterms.norm
                    _ ≤ ∑' e, A * (‖rate e s‖ * ρ' ^ arity e) :=
                      hterms.norm.tsum_le_tsum (fun e => by
                        simpa [A] using hterm s hs e) (Summable.mul_left A hrate.1)
                    _ = A * (∑' e, ‖rate e s‖ * ρ' ^ arity e) :=
                      hrate.1.tsum_mul_left A
                    _ ≤ A * ℓ s := mul_le_mul_of_nonneg_left hrate.2 hAnonneg
                calc
                  _ ≤ A * ℓ s := hsum
                  _ = B * (Λ s ^ n / (n.factorial : ℝ) * ℓ s) := by
                    dsimp [A, B]
                    ring
              have hcoef : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
                calc
                  ‖((j : ℂ) + 1)‖ = ‖(((j : ℝ) + 1 : ℝ) : ℂ)‖ := by
                    congr 1
                    push_cast
                    rfl
                  _ = ‖(j : ℝ) + 1‖ := by rw [Complex.norm_real]
                  _ = (j : ℝ) + 1 := Real.norm_of_nonneg (by positivity)
              have hPoint : ∀ s ∈ Ioc (0 : ℝ) u,
                  ‖(Real.exp (-(((j : ℝ) + 1) * ω * (u - s))) : ℂ) *
                    (((j : ℂ) + 1) * ∑' e, rate e s * Δ (j + arity e) s)‖ ≤
                      K * (ℓ s * Λ s ^ n / (n.factorial : ℝ)) := by
                intro s hs
                have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hu.2⟩
                have hℓs : 0 ≤ ℓ s := hℓ_nonneg s hs01
                have hΛs : 0 ≤ Λ s := hΛ_nonneg s hs01
                have hsum' := hsumAt s hs
                have hX : 0 ≤ ((j : ℝ) + 1) * ω * (u - s) := by
                  exact mul_nonneg (mul_nonneg (by positivity) hω)
                    (sub_nonneg.mpr hs.2)
                have hprop :
                    ‖(Real.exp (-(((j : ℝ) + 1) * ω * (u - s))) : ℂ)‖ ≤ 1 := by
                  calc
                    _ = Real.exp (-(((j : ℝ) + 1) * ω * (u - s))) := by
                      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
                    _ ≤ Real.exp 0 := Real.exp_le_exp_of_le (by linarith)
                    _ = 1 := by simp
                have hcoefSum : ((j : ℝ) + 1) *
                    ‖∑' e, rate e s * Δ (j + arity e) s‖ ≤
                      K * (ℓ s * Λ s ^ n / (n.factorial : ℝ)) := by
                  calc
                    _ ≤ ((j : ℝ) + 1) *
                        (B * (Λ s ^ n / (n.factorial : ℝ) * ℓ s)) :=
                          mul_le_mul_of_nonneg_left hsum' (by positivity)
                    _ = K * (ℓ s * Λ s ^ n / (n.factorial : ℝ)) := by
                          dsimp [K]
                          ring
                calc
                  ‖(Real.exp (-(((j : ℝ) + 1) * ω * (u - s))) : ℂ) *
                      (((j : ℂ) + 1) * ∑' e, rate e s * Δ (j + arity e) s)‖ =
                    ‖(Real.exp (-(((j : ℝ) + 1) * ω * (u - s))) : ℂ)‖ *
                      (((j : ℝ) + 1) *
                        ‖∑' e, rate e s * Δ (j + arity e) s‖) := by
                          rw [norm_mul, norm_mul, hcoef]
                  _ ≤ 1 * (K * (ℓ s * Λ s ^ n / (n.factorial : ℝ))) := by
                        apply mul_le_mul hprop hcoefSum (by positivity) (by positivity)
                  _ = K * (ℓ s * Λ s ^ n / (n.factorial : ℝ)) := one_mul _
              have hℓt : ContinuousOn ℓ (Icc (0 : ℝ) u) :=
                hℓ.mono (Icc_subset_Icc le_rfl hu.2)
              have hprofile : ContinuousOn
                  (fun s => ℓ s * Λ s ^ n / (n.factorial : ℝ)) (Icc (0 : ℝ) u) := by
                exact ((hℓt.mul ((hΛ_cont.mono (Icc_subset_Icc le_rfl hu.2)).pow n))
                  ).div_const (n.factorial : ℝ)
              have hGint : IntervalIntegrable
                  (fun s => K * (ℓ s * Λ s ^ n / (n.factorial : ℝ))) volume 0 u := by
                apply ContinuousOn.intervalIntegrable_of_Icc hu.1
                exact continuousOn_const.mul hprofile
              have hraw : ‖Δ (j + 1) u‖ ≤
                  ∫ s in (0 : ℝ)..u, K * (ℓ s * Λ s ^ n / (n.factorial : ℝ)) := by
                rw [heq j u hu]
                exact intervalIntegral.norm_integral_le_of_norm_le hu.1
                  (Eventually.of_forall fun s hs => hPoint s hs) hGint
              have hDuhamel : ‖Δ (j + 1) u‖ ≤
                  K * (Λ u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
                calc
                  _ ≤ ∫ s in (0 : ℝ)..u, K * (ℓ s * Λ s ^ n / (n.factorial : ℝ)) := hraw
                  _ = K * (∫ s in (0 : ℝ)..u, ℓ s * Λ s ^ n / (n.factorial : ℝ)) := by
                    rw [intervalIntegral.integral_const_mul]
                  _ = K * (Λ u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
                    rw [integral_rate_primitive_pow hℓ hu n]
              have hRlt : R n < R (n + 1) := by
                have := hRstep n
                linarith [hεpos]
              have hAbsorb : ((j : ℝ) + 1) * R n ^ j ≤ C * R (n + 1) ^ (j + 1) :=
                radius_step_absorb (hRpos n).le
                  hRlt.le hCpos.le
                  (by rw [hRstep n]; exact hCε) j
              have hΛu : 0 ≤ Λ u := hΛ_nonneg u hu
              have hfactor : 0 ≤ M * C ^ n *
                  (Λ u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by positivity
              calc
                ‖Δ (j + 1) u‖ ≤ K *
                    (Λ u ^ (n + 1) / ((n + 1).factorial : ℝ)) := hDuhamel
                _ = (M * C ^ n * (Λ u ^ (n + 1) / ((n + 1).factorial : ℝ))) *
                      (((j : ℝ) + 1) * R n ^ j) := by
                        dsimp [K, B]
                        ring
                _ ≤ (M * C ^ n * (Λ u ^ (n + 1) / ((n + 1).factorial : ℝ))) *
                      (C * R (n + 1) ^ (j + 1)) :=
                        mul_le_mul_of_nonneg_left hAbsorb hfactor
                _ = M * C ^ (n + 1) * Λ u ^ (n + 1) /
                      ((n + 1).factorial : ℝ) * R (n + 1) ^ (j + 1) := by
                        rw [pow_succ]
                        ring
    have hiter := hIter N le_rfl k t ht
    rw [hRend] at hiter
    have hLambdaPow : Λ t ^ N ≤ Λ 1 ^ N :=
      pow_le_pow_left₀ (hΛ_nonneg t ht) (hΛ_le t ht) N
    have hpref : 0 ≤ M * C ^ N / (N.factorial : ℝ) := by positivity
    have hFinal : ‖Δ k t‖ ≤ M * C ^ N * Λ 1 ^ N / (N.factorial : ℝ) * ρ' ^ k := by
      calc
        ‖Δ k t‖ ≤ M * C ^ N * Λ t ^ N / (N.factorial : ℝ) * ρ' ^ k := hiter
        _ = (M * C ^ N / (N.factorial : ℝ)) * Λ t ^ N * ρ' ^ k := by ring
        _ ≤ (M * C ^ N / (N.factorial : ℝ)) * Λ 1 ^ N * ρ' ^ k := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLambdaPow hpref) (pow_nonneg hρ'.le k)
        _ = M * C ^ N * Λ 1 ^ N / (N.factorial : ℝ) * ρ' ^ k := by ring
    have hfact : (N : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (N : ℝ) :=
      Real.pow_div_factorial_le_exp (x := (N : ℝ)) (by positivity) N
    have hratio : C ^ N * Λ 1 ^ N / (N.factorial : ℝ) ≤ q ^ N := by
      calc
        C ^ N * Λ 1 ^ N / (N.factorial : ℝ) =
            ((N : ℝ) ^ N / (N.factorial : ℝ)) * (Λ 1 / δ) ^ N := by
              dsimp [C]
              rw [div_pow]
              field_simp [hδpos.ne', Nat.factorial_ne_zero]
              ring
        _ ≤ Real.exp (N : ℝ) * (Λ 1 / δ) ^ N :=
          mul_le_mul_of_nonneg_right hfact
            (pow_nonneg (div_nonneg (hΛ_nonneg 1 (by norm_num)) hδpos.le) N)
        _ = q ^ N := by
          have hexp : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
            rw [← Real.exp_nat_mul 1 N]
            simp only [mul_one]
          dsimp [q]
          rw [hexp, ← mul_pow]
          ring
    calc
      ‖Δ k t‖ ≤ M * C ^ N * Λ 1 ^ N / (N.factorial : ℝ) * ρ' ^ k := hFinal
      _ = (M * ρ' ^ k) * (C ^ N * Λ 1 ^ N / (N.factorial : ℝ)) := by ring
      _ ≤ (M * ρ' ^ k) * q ^ N :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hM (pow_nonneg hρ'.le k))
      _ = M * ρ' ^ k * q ^ N := by ring
  have hC0 : 0 ≤ M * ρ' ^ k := mul_nonneg hM (pow_nonneg hρ'.le k)
  have hlim : Tendsto (fun n : ℕ => (M * ρ' ^ k) * q ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hq_tendsto
  have hNall : ∀ n : ℕ, ‖Δ k t‖ ≤ M * ρ' ^ k * q ^ n := by
    intro n
    have hpos := hNbound (n + 1) (Nat.succ_pos n)
    have hpow : q ^ (n + 1) ≤ q ^ n := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_left hq_lt.le (pow_nonneg hq_nonneg n)
    exact hpos.trans (mul_le_mul_of_nonneg_left hpow hC0)
  have hnormle : ‖Δ k t‖ ≤ 0 := ge_of_tendsto' hlim hNall
  have hnormzero : ‖Δ k t‖ = 0 := le_antisymm hnormle (norm_nonneg _)
  exact norm_eq_zero.mp hnormzero

end Hilbert16.MixedLayers
