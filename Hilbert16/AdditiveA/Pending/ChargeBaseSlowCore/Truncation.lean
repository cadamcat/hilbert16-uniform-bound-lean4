import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
/-! # The truncated charge sum against the fringe sum built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

namespace SlowChargeFactors

/-- The truncated charge sum of the coefficients `F n` is the fringe sum with the single prefactor
`(0, 0, 0, 0)` and the fringe coefficients `outer j · inner` of the factors, up to `e^{-decay ‖Q‖}`.
Proof sketch: `chargePrefactor d (0, 0, 0, 0) q Q = 1` (`cpow_zero`, `pow_zero`), so `chargeFringeSum` is
`∑_{n ≤ K} e^{-n(Q-q)} (∑_{j<J} outer_n j q ζ w Q⁻¹^j) inner_n R q (ζ 0) w` with `ζ = chargeArguments d q Q`.
For each `n ≤ K` apply `(Φ n).link` (proportion `≤` its `proportion₀`); take `proportion₀ := min` over
`n ≤ K`, `T_trunc := max 1 (max_n T_n)`, `decay := min_n decay_n`, `C_trunc := (K + 1) max_n C_n` (and `≥ 1`).
`‖exp (-(n : ℂ) * (Q - q))‖ = exp (-n (Q - q).re) ≤ 1`, since `(Q - q).re > s₀ log ‖Q‖ ≥ 0` for `‖Q‖ ≥ 1`
(`additiveWideClockRoom`). The charge-remainder term is nonnegative and is not needed.
Source: `06-additive.tex:1065–1089,1173–1183`. -/
theorem exists_slowCharge_truncation {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℕ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hs₀ : 0 ≤ s₀) (Φ : ∀ n, SlowChargeFactors d r θ₀ s₀ α₀ room upper (F n)) (K_budget : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T_trunc decay C_trunc : ℝ, 0 < decay ∧ 0 < C_trunc ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_trunc < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖(∑ n ∈ Finset.range (K_budget + 1),
              Complex.exp (-(n : ℂ) * (Q - q)) * F n q Q w) -
            chargeFringeSum d (fun _ => {((0 : ℤ), (0 : ℤ), (0 : ℕ), (0 : ℕ))})
              (fun n _ j R q ζ w => (Φ n).fringeCoeff j R q ζ w) K_budget J R q Q w‖ ≤
            C_trunc * ((1 + ‖Q‖) ^ C_trunc * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) +
              Real.exp (-(decay * ‖Q‖))) := by
  -- One link for each charge coefficient `n ≤ K_budget`; the proportion is the smallest of them.
  choose p0 hp0 hlink using fun n => (Φ n).link
  obtain ⟨n0, -, hmin⟩ :=
    Finset.exists_min_image (Finset.range (K_budget + 1)) p0 Finset.nonempty_range_add_one
  refine ⟨p0 n0, hp0 n0, fun proportion hproportion hle => ?_⟩
  -- At this proportion, each term has its own threshold, decay and constant.
  choose! Tn dn Cn hdn hCn hbd using fun n (hn : n ∈ Finset.range (K_budget + 1)) =>
    hlink n proportion hproportion (le_trans hle (hmin n hn))
  -- The decay is the smallest of the finitely many decays.
  obtain ⟨n1, hn1, hmin1⟩ :=
    Finset.exists_min_image (Finset.range (K_budget + 1)) dn Finset.nonempty_range_add_one
  have hS : 0 ≤ ∑ n ∈ Finset.range (K_budget + 1), |Tn n| :=
    Finset.sum_nonneg fun n _ => abs_nonneg _
  have hSC : 0 ≤ ∑ n ∈ Finset.range (K_budget + 1), Cn n :=
    Finset.sum_nonneg fun n hn => (hCn n hn).le
  refine ⟨1 + ∑ n ∈ Finset.range (K_budget + 1), |Tn n|, dn n1,
    1 + ∑ n ∈ Finset.range (K_budget + 1), Cn n, hdn n1 hn1, by linarith, ?_⟩
  intro q Q hQw hTQ w hw R hR1 hR2 hqR J hJ1 hJ2
  have hQw' := hQw
  simp only [additiveWideClockRoom, Set.mem_ofPred_eq] at hQw'
  obtain ⟨-, -, hslope, -, -⟩ := hQw'
  have hslope' : s₀ * Real.log ‖Q‖ < (Q - q).re := hslope
  have hQ1 : 1 < ‖Q‖ := by linarith
  have hlog : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg hQ1.le
  have hre : 0 ≤ (Q - q).re := by linarith [mul_nonneg hs₀ hlog]
  have hexp : ∀ n : ℕ, ‖Complex.exp (-(n : ℂ) * (Q - q))‖ ≤ 1 := by
    intro n
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre' : (-(n : ℂ) * (Q - q)).re = -((n : ℝ) * (Q - q).re) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
        Complex.natCast_im, Complex.sub_re]
      ring
    rw [hre']
    linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hre]
  -- With the fringe sum on the singleton prefactor `(0, 0, 0, 0)`, which equals `1`.
  have hfs : chargeFringeSum d (fun _ => {((0 : ℤ), (0 : ℤ), (0 : ℕ), (0 : ℕ))})
      (fun n _ j R q ζ w => (Φ n).fringeCoeff j R q ζ w) K_budget J R q Q w =
      ∑ n ∈ Finset.range (K_budget + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
        ((∑ j ∈ Finset.range J, (Φ n).outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j) *
          (Φ n).inner R q (chargeArguments d q Q 0) w) := by
    have h1 : chargePrefactor d (0, 0, 0, 0) q Q = 1 := by
      simp [chargePrefactor, chargePower]
    unfold chargeFringeSum chargeFringeTerm
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Finset.sum_singleton, h1, one_mul, SlowChargeFactors.fringeCoeff, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.range (K_budget + 1),
      ‖Complex.exp (-(n : ℂ) * (Q - q)) * F n q Q w -
          Complex.exp (-(n : ℂ) * (Q - q)) *
            ((∑ j ∈ Finset.range J, (Φ n).outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j) *
              (Φ n).inner R q (chargeArguments d q Q 0) w)‖ ≤
        Cn n * Real.exp (-(dn n1 * ‖Q‖)) := by
    intro n hn
    have hT : Tn n < ‖Q‖ := by
      have h2 : |Tn n| ≤ ∑ m ∈ Finset.range (K_budget + 1), |Tn m| :=
        Finset.single_le_sum (fun m _ => abs_nonneg (Tn m)) hn
      linarith [le_abs_self (Tn n)]
    have hb := hbd n hn q Q hQw hT w hw R hR1 hR2 hqR J hJ1 hJ2
    have hdec : Real.exp (-(dn n * ‖Q‖)) ≤ Real.exp (-(dn n1 * ‖Q‖)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (hmin1 n hn) (norm_nonneg Q)
      linarith
    rw [← mul_sub, norm_mul]
    have h3 := mul_le_mul (hexp n) hb (norm_nonneg _) zero_le_one
    rw [one_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hdec (hCn n hn).le)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hA : 0 ≤ (1 + ‖Q‖) ^ (1 + ∑ n ∈ Finset.range (K_budget + 1), Cn n) *
      ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by positivity
  have hE : 0 ≤ Real.exp (-(dn n1 * ‖Q‖)) := (Real.exp_pos _).le
  nlinarith [mul_nonneg hSC hA, hA, hE]

end SlowChargeFactors

end Hilbert16.AdditiveA
