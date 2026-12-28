import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-! # Geometric growth of a linear recursion with a convergent kernel -/

noncomputable section

namespace Hilbert16.AdditiveB

open scoped BigOperators

/- Proof sketch. Write `|μ| := Σ i, μ i`; for `ν < μ`, `|ν| = |μ| - |μ - ν|` and `μ - ν ≠ 0`.
`g x := Σ' α, a α * x ^ |α|` is finite for `0 ≤ x ≤ ρ` (comparison with `hsum`) and tends to
`a 0 = 0` as `x → 0⁺` (dominated convergence, or: `g x ≤ (x / ρ) g ρ` for `x ≤ ρ`, since every
term with `α ≠ 0` has `|α| ≥ 1`). Choose `Λ ≥ max (max Λ₁ 1) (1 / ρ)` with
`J₀ * g (1 / Λ) ≤ 1 / 2`, and `C := 2 * J₀ * max C₁ 0 + 1`. Strong induction on `μ` (well-founded
`<` on `Fin n → ℕ`): `δ μ ≤ J₀ C₁ Λ₁^{|μ|} + J₀ Σ_{ν<μ} a (μ - ν) C Λ^{|μ| - |μ - ν|}
≤ (C / 2) Λ^{|μ|} + C Λ^{|μ|} J₀ g (1 / Λ) ≤ C Λ^{|μ|}` (the finite sum over `ν < μ` is at most
the series over `α = μ - ν ≠ 0`, the map `ν ↦ μ - ν` being injective on `ν ≤ μ`). -/
/-- A nonnegative solution of `δ μ ≤ J₀ (φ μ + Σ_{ν<μ} a (μ - ν) δ ν)` with geometric forcing and
a kernel without constant term that converges at some positive radius grows at most
geometrically. Source: `06-additive.tex:357–415,594–664`. -/
theorem linear_recursion_geometric {n : ℕ} (a : (Fin n → ℕ) → ℝ) (ha : ∀ α, 0 ≤ a α)
    (ha0 : a 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) (hsum : Summable fun α => a α * ρ ^ (∑ i, α i))
    (J₀ C₁ Λ₁ : ℝ) (hJ₀ : 0 ≤ J₀) (hΛ₁ : 0 < Λ₁) (δ φ : (Fin n → ℕ) → ℝ)
    (hφ : ∀ μ, φ μ ≤ C₁ * Λ₁ ^ (∑ i, μ i)) (hδ0 : ∀ μ, 0 ≤ δ μ)
    (hδ : ∀ μ, δ μ ≤ J₀ * (φ μ + ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν)) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧ ∀ μ, δ μ ≤ C * Λ ^ (∑ i, μ i) := by
  classical
  let degree (μ : Fin n → ℕ) : ℕ := ∑ i, μ i
  let T : ℝ := ∑' α, a α * ρ ^ degree α
  have hT : 0 ≤ T := by
    apply tsum_nonneg
    intro α
    exact mul_nonneg (ha α) (pow_nonneg hρ.le _)
  let Λ : ℝ := max Λ₁ ((2 * J₀ * T + 1) / ρ)
  let C : ℝ := 2 * J₀ * max C₁ 0 + 1
  have hΛge : Λ₁ ≤ Λ := le_max_left _ _
  have hΛ₂ : (2 * J₀ * T + 1) / ρ ≤ Λ := le_max_right _ _
  have hΛpos : 0 < Λ := lt_of_lt_of_le hΛ₁ hΛge
  have hΛρ : 2 * J₀ * T + 1 ≤ Λ * ρ := (div_le_iff₀ hρ).mp hΛ₂
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  let q : ℝ := 1 / (Λ * ρ)
  have hqpos : 0 < q := by
    dsimp [q]
    positivity
  have hqle : q ≤ 1 / (2 * J₀ * T + 1) := by
    dsimp [q]
    exact one_div_le_one_div_of_le (by positivity) hΛρ
  have hJΤ : 0 ≤ J₀ * T := mul_nonneg hJ₀ hT
  have hcontract : J₀ * T * q ≤ 1 / 2 := by
    have hfrac : J₀ * T / (2 * J₀ * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by nlinarith [hJΤ])]
      nlinarith [hJΤ]
    calc
      J₀ * T * q ≤ J₀ * T * (1 / (2 * J₀ * T + 1)) :=
        mul_le_mul_of_nonneg_left hqle hJΤ
      _ = J₀ * T / (2 * J₀ * T + 1) := by ring
      _ ≤ 1 / 2 := hfrac
  have hdegree_pos (α : Fin n → ℕ) (hα : α ≠ 0) : 0 < degree α := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    have hcoord : 0 < α i := Nat.pos_of_ne_zero hi
    dsimp [degree]
    apply Finset.sum_pos' (fun j _ => Nat.zero_le (α j))
    exact ⟨i, Finset.mem_univ i, hcoord⟩
  have hsmall_le (α : Fin n → ℕ) :
      a α * (1 / Λ) ^ degree α ≤ q * (a α * ρ ^ degree α) := by
    by_cases hα : α = 0
    · subst α
      simp [ha0, degree]
    · have hk : 1 ≤ degree α := Nat.succ_le_iff.mpr (hdegree_pos α hα)
      have hqleone : q ≤ 1 := by
        calc
          q ≤ 1 / (2 * J₀ * T + 1) := hqle
          _ ≤ 1 := by
            rw [div_le_iff₀ (by nlinarith [hJΤ])]
            nlinarith [hJΤ]
      have hqpow : q ^ degree α ≤ q := by
        have hp : q ^ (degree α - 1) ≤ 1 := pow_le_one₀ hqpos.le hqleone
        calc
          q ^ degree α = q ^ (degree α - 1) * q := by
            rw [← Nat.sub_add_cancel hk, pow_add]
            simp
          _ ≤ 1 * q := mul_le_mul_of_nonneg_right hp hqpos.le
          _ = q := one_mul _
      have hone_div : 1 / Λ = q * ρ := by
        dsimp [q]
        field_simp
      calc
        a α * (1 / Λ) ^ degree α = a α * (q ^ degree α * ρ ^ degree α) := by
          rw [hone_div, mul_pow]
        _ ≤ a α * (q * ρ ^ degree α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hqpow (pow_nonneg hρ.le _)) (ha α)
        _ = q * (a α * ρ ^ degree α) := by ring
  have hsmall_summable : Summable (fun α => a α * (1 / Λ) ^ degree α) :=
    Summable.of_nonneg_of_le
      (fun α => mul_nonneg (ha α) (pow_nonneg (one_div_nonneg.mpr hΛpos.le) _))
      hsmall_le (hsum.mul_left q)
  have hkernel : (∑' α, a α * (1 / Λ) ^ degree α) ≤ q * T := by
    calc
      (∑' α, a α * (1 / Λ) ^ degree α) ≤
          ∑' α, q * (a α * ρ ^ degree α) :=
        hsmall_summable.tsum_le_tsum hsmall_le (hsum.mul_left q)
      _ = q * T := by simp [T, tsum_mul_left]
  have hdegree_lt {μ ν : Fin n → ℕ} (hν : ν ∈ Finset.Iio μ) :
      degree ν < degree μ := by
    have hlt : ν < μ := Finset.mem_Iio.mp hν
    rcases (Pi.lt_def.mp hlt) with ⟨hle, ⟨i, hi⟩⟩
    dsimp [degree]
    apply Finset.sum_lt_sum
    · intro j hj
      exact hle j
    · exact ⟨i, Finset.mem_univ i, hi⟩
  have hdegree_sub {μ ν : Fin n → ℕ} (hν : ν ∈ Finset.Iio μ) :
      degree μ = degree ν + degree (μ - ν) := by
    have hle : ν ≤ μ := (Pi.lt_def.mp (Finset.mem_Iio.mp hν)).1
    dsimp [degree]
    calc
      ∑ i, μ i = ∑ i, (ν i + (μ i - ν i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hle_i : ν i ≤ μ i := (Pi.le_def.mp hle) i
        omega
      _ = (∑ i, ν i) + ∑ i, (μ i - ν i) := Finset.sum_add_distrib
  have hkernel_finite (μ : Fin n → ℕ) :
      (∑ ν ∈ Finset.Iio μ, a (μ - ν) * (1 / Λ) ^ degree (μ - ν)) ≤
        ∑' α, a α * (1 / Λ) ^ degree α := by
    let f : (Fin n → ℕ) → ℝ := fun α => a α * (1 / Λ) ^ degree α
    have hinj : Set.InjOn (fun ν : Fin n → ℕ => μ - ν) (↑(Finset.Iio μ)) := by
      intro ν hν ν' hν' heq
      have hle : ν ≤ μ := (Pi.lt_def.mp (Finset.mem_Iio.mp hν)).1
      have hle' : ν' ≤ μ := (Pi.lt_def.mp (Finset.mem_Iio.mp hν')).1
      funext i
      have hi := congrFun heq i
      simp only [Pi.sub_apply] at hi
      have hle_i : ν i ≤ μ i := (Pi.le_def.mp hle) i
      have hle'_i : ν' i ≤ μ i := (Pi.le_def.mp hle') i
      omega
    calc
      (∑ ν ∈ Finset.Iio μ, f (μ - ν)) =
          ∑ α ∈ (Finset.Iio μ).image (fun ν => μ - ν), f α := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑' α, f α :=
        hsmall_summable.sum_le_tsum _ (by
          intro α hα
          exact mul_nonneg (ha α) (pow_nonneg (one_div_nonneg.mpr hΛpos.le) _))
  have hbound : ∀ k, ∀ μ, degree μ = k → δ μ ≤ C * Λ ^ degree μ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro μ hdeg
      have hsum_bound :
          (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) ≤
            C * Λ ^ degree μ * (∑ ν ∈ Finset.Iio μ,
              a (μ - ν) * (1 / Λ) ^ degree (μ - ν)) := by
        calc
          (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) ≤
              ∑ ν ∈ Finset.Iio μ,
                C * Λ ^ degree μ *
                  (a (μ - ν) * (1 / Λ) ^ degree (μ - ν)) := by
            apply Finset.sum_le_sum
            intro ν hν
            have hprev : δ ν ≤ C * Λ ^ degree ν := by
              apply ih (degree ν) ?_ ν rfl
              rw [← hdeg]
              exact hdegree_lt hν
            have hpow : Λ ^ degree ν = Λ ^ degree μ * (1 / Λ) ^ degree (μ - ν) := by
              rw [hdegree_sub hν, pow_add]
              rw [mul_assoc, ← mul_pow]
              rw [mul_one_div_cancel (ne_of_gt hΛpos), one_pow, mul_one]
            calc
              a (μ - ν) * δ ν ≤ a (μ - ν) * (C * Λ ^ degree ν) :=
                mul_le_mul_of_nonneg_left hprev (ha _)
              _ = C * Λ ^ degree μ *
                    (a (μ - ν) * (1 / Λ) ^ degree (μ - ν)) := by
                rw [hpow]
                ring
          _ = C * Λ ^ degree μ *
                (∑ ν ∈ Finset.Iio μ,
                  a (μ - ν) * (1 / Λ) ^ degree (μ - ν)) := by
              rw [Finset.mul_sum]
      have hsum_kernel :
          (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) ≤
            C * Λ ^ degree μ * (∑' α, a α * (1 / Λ) ^ degree α) := by
        calc
          (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) ≤
              C * Λ ^ degree μ *
                (∑ ν ∈ Finset.Iio μ,
                  a (μ - ν) * (1 / Λ) ^ degree (μ - ν)) := hsum_bound
          _ ≤ C * Λ ^ degree μ * (∑' α, a α * (1 / Λ) ^ degree α) :=
            mul_le_mul_of_nonneg_left (hkernel_finite μ)
              (mul_nonneg hCpos.le (pow_nonneg hΛpos.le _))
      have hrec : J₀ * (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) ≤
          (C / 2) * Λ ^ degree μ := by
        calc
          J₀ * (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) ≤
              J₀ * (C * Λ ^ degree μ *
                (∑' α, a α * (1 / Λ) ^ degree α)) :=
            mul_le_mul_of_nonneg_left hsum_kernel hJ₀
          _ = C * Λ ^ degree μ *
                (J₀ * (∑' α, a α * (1 / Λ) ^ degree α)) := by ring
          _ ≤ C * Λ ^ degree μ * (1 / 2) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCpos.le (pow_nonneg hΛpos.le _))
            calc
              J₀ * (∑' α, a α * (1 / Λ) ^ degree α) ≤ J₀ * (q * T) :=
                mul_le_mul_of_nonneg_left hkernel hJ₀
              _ = J₀ * T * q := by ring
              _ ≤ 1 / 2 := hcontract
          _ = (C / 2) * Λ ^ degree μ := by ring
      have hforce : J₀ * φ μ ≤ (C / 2) * Λ ^ degree μ := by
        have hpow : Λ₁ ^ degree μ ≤ Λ ^ degree μ :=
          pow_le_pow_left₀ (le_of_lt hΛ₁) hΛge _
        have hmax_nonneg : 0 ≤ max C₁ 0 := le_max_right _ _
        have hphi : φ μ ≤ max C₁ 0 * Λ ^ degree μ := by
          calc
            φ μ ≤ C₁ * Λ₁ ^ degree μ := hφ μ
            _ ≤ max C₁ 0 * Λ₁ ^ degree μ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hΛ₁) _)
            _ ≤ max C₁ 0 * Λ ^ degree μ :=
              mul_le_mul_of_nonneg_left hpow hmax_nonneg
        have hscalar : J₀ * max C₁ 0 ≤ C / 2 := by
          dsimp [C]
          nlinarith [mul_nonneg hJ₀ hmax_nonneg]
        calc
          J₀ * φ μ ≤ J₀ * (max C₁ 0 * Λ ^ degree μ) :=
            mul_le_mul_of_nonneg_left hphi hJ₀
          _ ≤ (C / 2) * Λ ^ degree μ :=
            calc
              J₀ * (max C₁ 0 * Λ ^ degree μ) =
                  (J₀ * max C₁ 0) * Λ ^ degree μ := by ring
              _ ≤ (C / 2) * Λ ^ degree μ :=
                mul_le_mul_of_nonneg_right hscalar (pow_nonneg hΛpos.le (degree μ))
      calc
        δ μ ≤ J₀ * (φ μ + ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) := hδ μ
        _ = J₀ * φ μ + J₀ * (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) := by ring
        _ ≤ (C / 2) * Λ ^ degree μ + (C / 2) * Λ ^ degree μ := add_le_add hforce hrec
        _ = C * Λ ^ degree μ := by ring
  refine ⟨C, Λ, hCpos, hΛpos, ?_⟩
  intro μ
  exact hbound (degree μ) μ rfl

end Hilbert16.AdditiveB
