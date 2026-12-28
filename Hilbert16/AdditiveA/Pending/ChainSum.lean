import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Basic
/-! # Telescoping along a dyadic chain of anchors -/

noncomputable section

namespace Hilbert16.AdditiveA

private lemma norm_sub_chain_le_sum_norm {α E : Type*} [SeminormedAddCommGroup E]
    (f : α → E) (x : ℕ → α) (n : ℕ) :
    ‖f (x n) - f (x 0)‖ ≤ ∑ k ∈ Finset.range n, ‖f (x (k + 1)) - f (x k)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        ‖f (x (n + 1)) - f (x 0)‖ ≤
            ‖f (x (n + 1)) - f (x n)‖ + ‖f (x n) - f (x 0)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖f (x (n + 1)) - f (x n)‖ +
            ∑ k ∈ Finset.range n, ‖f (x (k + 1)) - f (x k)‖ := add_le_add le_rfl ih
        _ = _ := by ac_rfl

private lemma one_le_two_pow_real (n : ℕ) : (1 : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      nlinarith

private lemma succ_le_two_pow_real (n : ℕ) : (n + 1 : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      push_cast
      nlinarith [one_le_two_pow_real n]

/- Proof sketch. Prove by induction on `n` that `‖Φ R' - Φ R₀‖ ≤ A ∑_{k < n} exp (-κ 2^k R₀)`
for every `R'` with `R₀ ≤ R' ≤ R` and `R' ≤ 2 ^ n R₀`: for `R' > 2 ^ n R₀` (step `n + 1`) insert
`R₁ = 2 ^ n R₀` (then `R₁ ≤ R' ≤ 2 R₁`, `R' ≤ R`) and use `hstep` and the triangle inequality.
Since `2 ^ k ≥ k + 1` and `κ R₀ > 0`, `∑_{k<n} exp (-κ 2^k R₀) ≤ ∑_k exp (-κ R₀) ^ (k+1)
= exp (-κ R₀) / (1 - exp (-κ R₀))` (`tsum_geometric_of_lt_one`). Take `n` with `R ≤ 2 ^ n R₀`
(`pow_unbounded_of_one_lt`). -/
/-- Differences of neighboring anchors that decay exponentially sum to a
geometric bound along the dyadic chain from `R₀` to `R`. -/
theorem chain_telescope {E : Type*} [SeminormedAddCommGroup E] {Φ : ℝ → E} {R₀ R A κ : ℝ}
    (hR₀ : 0 < R₀) (hR₀R : R₀ ≤ R) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hstep : ∀ R₁ R₂ : ℝ, R₀ ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ → R₂ ≤ R →
      ‖Φ R₂ - Φ R₁‖ ≤ A * Real.exp (-κ * R₁)) :
    ‖Φ R - Φ R₀‖ ≤ A * Real.exp (-κ * R₀) / (1 - Real.exp (-κ * R₀)) := by
  obtain ⟨n, hnlt⟩ := pow_unbounded_of_one_lt (R / R₀) (by norm_num : (1 : ℝ) < 2)
  have hn : R ≤ 2 ^ n * R₀ := by
    apply le_of_lt
    rw [div_lt_iff₀ hR₀] at hnlt
    nlinarith
  let x : ℕ → ℝ := fun k => min R (2 ^ k * R₀)
  have hx0 : x 0 = R₀ := by simp [x, hR₀R]
  have hxn : x n = R := by
    dsimp [x]
    exact min_eq_left hn
  have hpowstep (k : ℕ) : 2 ^ k * R₀ ≤ 2 ^ (k + 1) * R₀ := by
    have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
    rw [pow_succ]
    nlinarith [mul_nonneg hp hR₀.le]
  have hstepBound (k : ℕ) :
      ‖Φ (x (k + 1)) - Φ (x k)‖ ≤ A * Real.exp (-κ * (2 ^ k * R₀)) := by
    by_cases hk : 2 ^ k * R₀ ≤ R
    · have hpow := hpowstep k
      have hxle : x k ≤ x (k + 1) := by
        dsimp [x]
        rw [min_eq_right hk]
        exact le_min hk hpow
      have hR1 : R₀ ≤ x k := by
        dsimp [x]
        apply le_min hR₀R
        calc
          R₀ = 1 * R₀ := by ring
          _ ≤ 2 ^ k * R₀ := mul_le_mul_of_nonneg_right (one_le_two_pow_real k) hR₀.le
      have hR2 : x (k + 1) ≤ R := by
        dsimp [x]
        exact min_le_left _ _
      have hdouble : x (k + 1) ≤ 2 * x k := by
        dsimp [x]
        rw [min_eq_right hk]
        exact (min_le_right _ _).trans (by rw [pow_succ]; ring_nf; nlinarith)
      have hs := hstep (x k) (x (k + 1)) hR1 hxle hdouble hR2
      simpa [x, min_eq_right hk] using hs
    · have hRlt : R < 2 ^ k * R₀ := lt_of_not_ge hk
      have hnext : R ≤ 2 ^ (k + 1) * R₀ := (le_of_lt hRlt).trans (hpowstep k)
      have hleft : min R (2 ^ k * R₀) = R := min_eq_left (le_of_lt hRlt)
      have hright : min R (2 ^ (k + 1) * R₀) = R := min_eq_left hnext
      rw [show x (k + 1) = min R (2 ^ (k + 1) * R₀) by rfl,
        show x k = min R (2 ^ k * R₀) by rfl, hright, hleft]
      simp
      positivity
  have hchain := norm_sub_chain_le_sum_norm Φ x n
  rw [hxn, hx0] at hchain
  have hsum :
      (∑ k ∈ Finset.range n, ‖Φ (x (k + 1)) - Φ (x k)‖) ≤
        A * ∑ k ∈ Finset.range n, Real.exp (-κ * (2 ^ k * R₀)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, A * Real.exp (-κ * (2 ^ k * R₀)) :=
        Finset.sum_le_sum fun k hk => hstepBound k
      _ = A * ∑ k ∈ Finset.range n, Real.exp (-κ * (2 ^ k * R₀)) := by rw [Finset.mul_sum]
  have hκR₀ : 0 < κ * R₀ := mul_pos hκ hR₀
  have hq : Real.exp (-κ * R₀) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_strictMono (by nlinarith [hκR₀])
  have hgeom :
      (∑ k ∈ Finset.range n, Real.exp (-κ * (2 ^ k * R₀))) ≤
        Real.exp (-κ * R₀) / (1 - Real.exp (-κ * R₀)) := by
    let q : ℝ := Real.exp (-κ * R₀)
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt : q < 1 := by simpa [q] using hq
    have hterm (k : ℕ) : Real.exp (-κ * (2 ^ k * R₀)) ≤ q ^ (k + 1) := by
      have harg : -κ * (2 ^ k * R₀) ≤ (k + 1 : ℝ) * (-κ * R₀) := by
        have hm := mul_le_mul_of_nonneg_right (succ_le_two_pow_real k) hκR₀.le
        nlinarith [hm]
      calc
        Real.exp (-κ * (2 ^ k * R₀)) ≤ Real.exp ((k + 1 : ℝ) * (-κ * R₀)) :=
          Real.exp_le_exp.mpr harg
        _ = q ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          simp
    calc
      _ ≤ ∑ k ∈ Finset.range n, q ^ (k + 1) :=
        Finset.sum_le_sum fun k hk => hterm k
      _ = q * ∑ k ∈ Finset.range n, q ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [pow_succ]
        ring
      _ ≤ q * ∑' k : ℕ, q ^ k := by
        apply mul_le_mul_of_nonneg_left
        · exact (summable_geometric_of_lt_one hq_nonneg hq_lt).sum_le_tsum _
            (by intro k hk; positivity)
        · exact hq_nonneg
      _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nonneg hq_lt]
      _ = q / (1 - q) := by rw [div_eq_mul_inv]
      _ = Real.exp (-κ * R₀) / (1 - Real.exp (-κ * R₀)) := by rfl
  calc
    ‖Φ R - Φ R₀‖ ≤ ∑ k ∈ Finset.range n, ‖Φ (x (k + 1)) - Φ (x k)‖ := hchain
    _ ≤ A * ∑ k ∈ Finset.range n, Real.exp (-κ * (2 ^ k * R₀)) := hsum
    _ ≤ A * (Real.exp (-κ * R₀) / (1 - Real.exp (-κ * R₀))) := by
      exact mul_le_mul_of_nonneg_left hgeom hA
    _ = A * Real.exp (-κ * R₀) / (1 - Real.exp (-κ * R₀)) := by ring

end Hilbert16.AdditiveA
