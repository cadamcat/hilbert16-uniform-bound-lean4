import Hilbert16.AdditiveA.Pending.AbsorbExp
/-! # Absorbing the polynomial losses of the neighbor comparison -/

noncomputable section

namespace Hilbert16.AdditiveA

private theorem exists_rpow_mul_exp_le_bound (N κ : ℝ) (hN : 0 ≤ N) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      R ^ N * Real.exp (-(κ * R)) ≤ K * Real.exp (-(κ / 2 * R)) := by
  let f : ℝ → ℝ := fun x => x ^ N * Real.exp (-(κ / 2 * x))
  have hf_tendsto : Filter.Tendsto f Filter.atTop (nhds 0) := by
    simpa [f] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N (κ / 2) (by linarith)
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop, f x ≤ 1 := by
    filter_upwards [hf_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hx
    exact hx.le
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hsmall
  let T : ℝ := max 1 X
  have hT : 1 ≤ T := le_max_left _ _
  have hXT : X ≤ T := le_max_right _ _
  refine ⟨max 1 (T ^ N), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro R hR
  have hgrowth : f R ≤ max 1 (T ^ N) := by
    by_cases hRT : R ≤ T
    · have hpow : R ^ N ≤ T ^ N := Real.rpow_le_rpow (by linarith) hRT hN
      have hexp : Real.exp (-(κ / 2 * R)) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        have hκR : 0 ≤ κ / 2 * R := mul_nonneg (by linarith) (by linarith)
        linarith
      have hmul := mul_le_mul hpow hexp (le_of_lt (Real.exp_pos _))
        (Real.rpow_nonneg (by positivity) N)
      have hmiddle : f R ≤ T ^ N := by
        dsimp [f]
        simpa using hmul
      exact hmiddle.trans (le_max_right _ _)
    · have hTR : T < R := lt_of_not_ge hRT
      exact (hX R (le_trans hXT hTR.le)).trans (le_max_left _ _)
  have hexp : Real.exp (-(κ * R)) =
      Real.exp (-(κ / 2 * R)) * Real.exp (-(κ / 2 * R)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    R ^ N * Real.exp (-(κ * R)) = f R * Real.exp (-(κ / 2 * R)) := by
      rw [hexp]
      dsimp [f]
      ring
    _ ≤ max 1 (T ^ N) * Real.exp (-(κ / 2 * R)) :=
      mul_le_mul_of_nonneg_right hgrowth (le_of_lt (Real.exp_pos _))

/- Proof sketch. For `R ≥ 1`, `((8 R) ^ (2 C) exp (8 C)) ^ 4 = 8 ^ (8 C) exp (32 C) R ^ (8 C)`
(`Real.mul_rpow`, `← Real.rpow_natCast`, `← Real.rpow_mul`, `← Real.exp_nat_mul` or
`pow` of `exp`), and `R ^ (8 C) * R * R ^ (W D) = R ^ N` with `N = 8 C + 1 + W D ≥ 0`
(`Real.rpow_add`, `Real.rpow_one`, `Real.rpow_natCast`). Apply `exists_rpow_mul_exp_le N (21/4)`
and take `K = (Kfix 8 ^ (8 C) exp (32 C) A ^ D + 1) K₀` (positive). -/
/-- The polynomial losses of the neighbor comparison are absorbed by half of
the exponential rate. -/
theorem neighbor_bound_absorb (C W Kfix A : ℝ) (D : ℕ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hK : 0 ≤ Kfix) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      Kfix * ((8 * R) ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R * Real.exp (-(21 / 4) * R) *
          (A ^ D * R ^ (W * D)) ≤ K * Real.exp (-(21 / 8) * R) := by
  let N : ℝ := 8 * C + 1 + W * D
  let M : ℝ := Kfix * 8 ^ (8 * C) * Real.exp (32 * C) * A ^ D
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  obtain ⟨K₀, hK₀, hbound⟩ :=
    exists_rpow_mul_exp_le_bound N (21 / 4) hN (by norm_num)
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  refine ⟨(M + 1) * K₀, mul_pos (by linarith) hK₀, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hloss :
      ((8 * R) ^ (2 * C) * Real.exp (8 * C)) ^ 4 =
        8 ^ (8 * C) * Real.exp (32 * C) * R ^ (8 * C) := by
    calc
      ((8 * R) ^ (2 * C) * Real.exp (8 * C)) ^ 4 =
          ((8 * R) ^ (2 * C)) ^ 4 * (Real.exp (8 * C)) ^ 4 := by rw [mul_pow]
      _ = ((8 * R) ^ (2 * C)) ^ 4 * Real.exp (32 * C) := by
        rw [← Real.exp_nat_mul (8 * C) 4]
        congr 1
        ring_nf
      _ = (8 * R) ^ ((2 * C) * (4 : ℝ)) * Real.exp (32 * C) := by
        rw [← Real.rpow_natCast ((8 * R) ^ (2 * C)) 4,
          ← Real.rpow_mul (by positivity : 0 ≤ 8 * R)]
        rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num]
      _ = (8 * R) ^ (8 * C) * Real.exp (32 * C) := by
        ring_nf
      _ = 8 ^ (8 * C) * Real.exp (32 * C) * R ^ (8 * C) := by
        rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ R)]
        ring_nf
  have hRpow : R ^ (8 * C) * R * R ^ (W * D) = R ^ N := by
    dsimp [N]
    calc
      R ^ (8 * C) * R * R ^ (W * D) = R ^ (8 * C) * R ^ (1 : ℝ) * R ^ (W * D) := by
        rw [Real.rpow_one]
      _ = R ^ ((8 * C + 1) + W * D) := by
        rw [← Real.rpow_add hRpos, ← Real.rpow_add hRpos]
      _ = R ^ (8 * C + 1 + W * D) := by congr 1
  have hcore : R ^ N * Real.exp (-(21 / 4) * R) ≤ K₀ * Real.exp (-(21 / 8) * R) := by
    simpa [show (21 / 4 : ℝ) / 2 = 21 / 8 by norm_num] using hbound R hR
  have hrewrite :
      Kfix * ((8 * R) ^ (2 * C) * Real.exp (8 * C)) ^ 4 * R *
          Real.exp (-(21 / 4) * R) * (A ^ D * R ^ (W * D)) =
        M * (R ^ N * Real.exp (-(21 / 4) * R)) := by
    rw [hloss]
    calc
      Kfix * (8 ^ (8 * C) * Real.exp (32 * C) * R ^ (8 * C)) * R *
          Real.exp (-(21 / 4) * R) * (A ^ D * R ^ (W * D)) =
        M * (R ^ (8 * C) * R * R ^ (W * D) * Real.exp (-(21 / 4) * R)) := by
          dsimp [M]
          ring
      _ = M * (R ^ N * Real.exp (-(21 / 4) * R)) := by rw [hRpow]
  rw [hrewrite]
  calc
    M * (R ^ N * Real.exp (-(21 / 4) * R)) ≤
        M * (K₀ * Real.exp (-(21 / 8) * R)) := mul_le_mul_of_nonneg_left hcore hM
    _ ≤ (M + 1) * (K₀ * Real.exp (-(21 / 8) * R)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (le_of_lt hK₀) (le_of_lt (Real.exp_pos _)))
    _ = (M + 1) * K₀ * Real.exp (-(21 / 8) * R) := by ring

end Hilbert16.AdditiveA
