import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # The truncated residual charge sum against the fringe sum of slow expansions -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom chargeFringeSum chargeFringeTerm)
open scoped BigOperators

/-- If each charge coefficient `F K n` with `n ≤ K` is the fringe term of its slow expansion up to `e^{-c ‖Q‖}`,
the truncated charge sum is the fringe sum up to `e^{-decay ‖Q‖}`.
Proof sketch: unfold `chargeFringeSum`; the difference is `∑_{n ≤ K} e^{-n(Q-q)} (F K n … - chargeFringeTerm …)`.
`‖exp (-(n : ℂ) * (Q - q))‖ = exp (-n (Q - q).re) ≤ 1` since `(Q - q).re > s₀ log ‖Q‖ ≥ 0` for `‖Q‖ ≥ 1` (wide clock
room; `T_trunc ≥ 1`). Apply `hlink upper K n` for each `n ≤ K` (finitely many): `proportion₀ := min_n`, `T_trunc :=
max 1 (max_n T_n)`, `decay := min_n decay_n`, `C_trunc := (K + 1) max_n C_n`. Source: `06-additive.tex:1155–1183`. -/
theorem exists_slowExpansion_truncation {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} (hs₀ : 0 ≤ s₀)
    {F : Bool → ℕ → ℕ → ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (E : ∀ upper n, SlowChargeExpansion d r θ₀ α₀ room upper)
    (hlink : ∀ (upper : Bool) (K n : ℕ), n ≤ K → ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖F upper K n R q Q w - chargeFringeTerm d (E upper n).prefactors (E upper n).fringe J R q Q w‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)))
    (upper : Bool) (K_budget : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T_trunc decay C_trunc : ℝ, 0 < decay ∧ 0 < C_trunc ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_trunc < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖(∑ n ∈ Finset.range (K_budget + 1),
              Complex.exp (-(n : ℂ) * (Q - q)) * F upper K_budget n R q Q w) -
            chargeFringeSum d (fun n => (E upper n).prefactors) (fun n => (E upper n).fringe)
              K_budget J R q Q w‖ ≤
            C_trunc * Real.exp (-(decay * ‖Q‖)) := by
  -- One link for each charge coefficient `n ≤ K_budget`; the proportion is the smallest of them.
  choose! p0 hp0 hl using fun n (hn : n ≤ K_budget) => hlink upper K_budget n hn
  obtain ⟨n0, hn0, hmin⟩ :=
    Finset.exists_min_image (Finset.range (K_budget + 1)) p0 Finset.nonempty_range_add_one
  refine ⟨p0 n0, hp0 n0 (Finset.mem_range_succ_iff.mp hn0), fun proportion hproportion hle => ?_⟩
  -- At this proportion, each term has its own threshold, decay and constant.
  choose! Tn dn Cn hdn hCn hbd using fun n (hn : n ∈ Finset.range (K_budget + 1)) =>
    hl n (Finset.mem_range_succ_iff.mp hn) proportion hproportion (le_trans hle (hmin n hn))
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
  have hfs : chargeFringeSum d (fun n => (E upper n).prefactors) (fun n => (E upper n).fringe)
      K_budget J R q Q w = ∑ n ∈ Finset.range (K_budget + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
        chargeFringeTerm d (E upper n).prefactors (E upper n).fringe J R q Q w := rfl
  rw [hfs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.range (K_budget + 1),
      ‖Complex.exp (-(n : ℂ) * (Q - q)) * F upper K_budget n R q Q w -
          Complex.exp (-(n : ℂ) * (Q - q)) *
            chargeFringeTerm d (E upper n).prefactors (E upper n).fringe J R q Q w‖ ≤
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
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Hilbert16.AdditiveB
