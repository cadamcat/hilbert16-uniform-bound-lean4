import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.PolyCoeffFacts
import Hilbert16.AdditiveA.Pending.PolyMajorant
/-! # The fiber majorant recursion is non-singular -/

noncomputable section

namespace Hilbert16.AdditiveA

open Polynomial

private theorem coeff_pow_eq_of_coeff_eq {R : Type*} [Semiring R] (P Q : R[X]) (k : ℕ)
    (h : ∀ i ≤ k, P.coeff i = Q.coeff i) :
    ∀ j, ∀ d ≤ k, (P ^ j).coeff d = (Q ^ j).coeff d := by
  intro j
  induction j with
  | zero =>
      intro d hd
      simp
  | succ j ih =>
      intro d hd
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      have hx1 : x.1 ≤ k := by omega
      have hx2 : x.2 ≤ k := by omega
      rw [ih x.1 hx1, h x.2 hx2]

private theorem coeff_pow_zero_of_lt {R : Type*} [Semiring R] (P : R[X])
    (hP0 : P.coeff 0 = 0) : ∀ j, ∀ k < j, (P ^ j).coeff k = 0 := by
  intro j
  induction j with
  | zero =>
      intro k hk
      omega
  | succ j ih =>
      intro k hk
      rw [pow_succ, coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, hP0, mul_zero]
      · have hx1 : x.1 < j := by omega
        rw [ih x.1 hx1, zero_mul]

private def fiberPolyTrunc (m : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (if i = 0 then 0 else m i) * X ^ i

private lemma fiberPolyTrunc_eq_Ico (m : ℕ → ℝ) (n : ℕ) :
    fiberPolyTrunc m n = ∑ i ∈ Finset.Ico 1 (n + 1), C (m i) * X ^ i := by
  dsimp [fiberPolyTrunc]
  rw [Finset.sum_range_succ']
  simp
  have hshift : (∑ i ∈ Finset.range n, C (m (i + 1)) * X ^ (i + 1)) =
      ∑ i ∈ Finset.range n, C (m (1 + i)) * X ^ (1 + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : i + 1 = 1 + i := by omega
    rw [h]
  have hup : n + 1 = 1 + n := by omega
  rw [hshift, hup, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

private lemma fiberPolyTrunc_coeff (m : ℕ → ℝ) (n d : ℕ) :
    (fiberPolyTrunc m n).coeff d = if d ∈ Finset.Ico 1 (n + 1) then m d else 0 := by
  rw [fiberPolyTrunc_eq_Ico]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d ∈ Finset.Ico 1 (n + 1)
  · rw [if_pos hd, Finset.sum_eq_single d]
    · simp
    · intro b hb hbd
      simp [hbd.symm]
    · intro hnot
      exact (hnot hd).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro b hb
    have hbd : d ≠ b := by
      intro h
      subst b
      exact hd hb
    simp [hbd]

private lemma fiberPolyTrunc_coeff_agree (m : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (i : ℕ) (hi : i ≤ k) :
    (fiberPolyTrunc m k).coeff i = (fiberPolyTrunc m n).coeff i := by
  rw [fiberPolyTrunc_coeff, fiberPolyTrunc_coeff]
  have hik : i ∈ Finset.Ico 1 (k + 1) ↔ i ∈ Finset.Ico 1 (n + 1) := by
    simp only [Finset.mem_Ico]
    omega
  simp [hik]

private lemma fiberPolyTrunc_coeff_zero (m : ℕ → ℝ) (n : ℕ) :
    (fiberPolyTrunc m n).coeff 0 = 0 := by
  rw [fiberPolyTrunc_coeff]
  simp

private lemma fiberPolyTrunc_eval_one (m : ℕ → ℝ) (n : ℕ) :
    (fiberPolyTrunc m n).eval 1 = ∑ i ∈ Finset.Ico 1 (n + 1), m i := by
  rw [fiberPolyTrunc_eq_Ico]
  simp [Polynomial.eval_finsetSum]

private lemma fiberPolyTrunc_coeff_nonneg (m : ℕ → ℝ) (n : ℕ)
    (hm : ∀ i, 0 ≤ m i) : ∀ d, 0 ≤ (fiberPolyTrunc m n).coeff d := by
  intro d
  rw [fiberPolyTrunc_coeff]
  split_ifs with hd
  · exact hm d
  · exact le_rfl

private lemma fiberPolyTrunc_pow_sum_coeff_le (m : ℕ → ℝ)
    (hm : ∀ i, 0 ≤ m i) (n j : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((fiberPolyTrunc m n) ^ j).coeff k) ≤
      (∑ i ∈ Finset.Ico 1 (n + 1), m i) ^ j := by
  have hcoeff : ∀ k, 0 ≤ (fiberPolyTrunc m n).coeff k :=
    fiberPolyTrunc_coeff_nonneg m n hm
  have hpow : ∀ k, 0 ≤ ((fiberPolyTrunc m n) ^ j).coeff k :=
    poly_majorant_facts.2.1 _ hcoeff j
  have heval := poly_majorant_facts.2.2 ((fiberPolyTrunc m n) ^ j) hpow
    (1 : ℝ) (by norm_num) (n + 1)
  simp only [one_pow, mul_one] at heval
  rw [Polynomial.eval_pow, fiberPolyTrunc_eval_one] at heval
  exact heval

private lemma sum_half_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h_eq : ∀ m, ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j =
      2 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2) := by ring
        linarith
  rw [h_eq]
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma geom_sum_le_two {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), u ^ j ≤ 2 := by
  have h_le : ∀ j, u ^ j ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hu hu0 (by positivity)
  calc
    ∑ j ∈ Finset.range (n + 1), u ^ j ≤
        ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => h_le j
    _ ≤ 2 := sum_half_pow_le n

private lemma fiberGevreyMajorant_nonneg {ε θ B s r : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) :
    ∀ k, 0 ≤ fiberGevreyMajorant ε θ B s r k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero =>
          rw [fiberGevreyMajorant_zero]
          exact hr
      | succ k =>
          rw [fiberGevreyMajorant_succ]
          refine mul_nonneg hε ?_
          refine add_nonneg ?_ ?_
          · refine add_nonneg (ih k (by omega)) ?_
            apply Finset.sum_nonneg
            intro i hi
            exact mul_nonneg (pow_nonneg hθ0 _) (ih i (Finset.mem_range.mp hi))
          · apply Finset.sum_nonneg
            intro m hm
            have hBs : 0 ≤ B / s ^ m := div_nonneg hB (pow_nonneg hs.le m)
            refine mul_nonneg hBs ?_
            have hq : ∀ d, 0 ≤ (fiberPolyTrunc (fiberGevreyMajorant ε θ B s r) k).coeff d := by
              intro d
              rw [fiberPolyTrunc_coeff]
              split_ifs with hd
              · have hd' := Finset.mem_Ico.mp hd
                exact ih d hd'.2
              · exact le_rfl
            exact poly_majorant_facts.2.1 _ hq m k

private lemma fiberGevreyMajorant_step_eq (ε θ B s r : ℝ) (n k : ℕ) (hkn : k ≤ n) :
    fiberGevreyMajorant ε θ B s r (k + 1) =
      ε * (fiberGevreyMajorant ε θ B s r k +
        ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * fiberGevreyMajorant ε θ B s r i +
        ∑ m ∈ Finset.range (n + 1), B / s ^ m *
          ((fiberPolyTrunc (fiberGevreyMajorant ε θ B s r) n ^ m).coeff k)) := by
  set μ := fiberGevreyMajorant ε θ B s r
  have h_unfold : μ (k + 1) = ε * (μ k +
      ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * μ i +
      ∑ m ∈ Finset.range (k + 1), B / s ^ m *
        ((fiberPolyTrunc μ k ^ m).coeff k)) := by
    change fiberGevreyMajorant ε θ B s r (k + 1) = _
    rw [fiberGevreyMajorant_succ]
    rfl
  have hcoeff : ∀ m,
      ((fiberPolyTrunc μ k) ^ m).coeff k = ((fiberPolyTrunc μ n) ^ m).coeff k := by
    intro m
    exact coeff_pow_eq_of_coeff_eq (fiberPolyTrunc μ k) (fiberPolyTrunc μ n) k
      (fun i hi => fiberPolyTrunc_coeff_agree μ hkn i hi) m k le_rfl
  have hforce :
      (∑ m ∈ Finset.range (k + 1), B / s ^ m * ((fiberPolyTrunc μ k ^ m).coeff k)) =
        ∑ m ∈ Finset.range (n + 1), B / s ^ m * ((fiberPolyTrunc μ n ^ m).coeff k) := by
    calc
      (∑ m ∈ Finset.range (k + 1), B / s ^ m * ((fiberPolyTrunc μ k ^ m).coeff k)) =
          ∑ m ∈ Finset.range (k + 1), B / s ^ m * ((fiberPolyTrunc μ n ^ m).coeff k) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hcoeff m]
      _ = ∑ m ∈ Finset.range (n + 1), B / s ^ m * ((fiberPolyTrunc μ n ^ m).coeff k) := by
        have hq0 : (fiberPolyTrunc μ n).coeff 0 = 0 := fiberPolyTrunc_coeff_zero μ n
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro m hm hnot
        rw [Finset.mem_range] at hm hnot
        have hkm : k < m := by omega
        rw [coeff_pow_zero_of_lt (fiberPolyTrunc μ n) hq0 m k hkm, mul_zero]
  rw [h_unfold, hforce]

private def fiberConvolution (θ : ℝ) (μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * μ i

private lemma fiberConvolution_zero (θ : ℝ) (μ : ℕ → ℝ) :
    fiberConvolution θ μ 0 = μ 0 := by
  simp [fiberConvolution]

private lemma fiberConvolution_succ (θ : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    fiberConvolution θ μ (k + 1) = μ (k + 1) + θ * fiberConvolution θ μ k := by
  change (∑ i ∈ Finset.range (k + 1 + 1), θ ^ (k + 1 - i) * μ i) =
    μ (k + 1) + θ * ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * μ i
  rw [Finset.sum_range_succ]
  have hpow : ∀ i ∈ Finset.range (k + 1), θ ^ (k + 1 - i) =
      θ ^ (k - i) * θ := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
  have hfirst : (∑ i ∈ Finset.range (k + 1), θ ^ (k + 1 - i) * μ i) =
      θ * ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * μ i := by
    calc
      (∑ i ∈ Finset.range (k + 1), θ ^ (k + 1 - i) * μ i) =
          ∑ i ∈ Finset.range (k + 1), θ * (θ ^ (k - i) * μ i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpow i hi]
        ring
      _ = θ * ∑ i ∈ Finset.range (k + 1), θ ^ (k - i) * μ i := by
        rw [← Finset.mul_sum]
  rw [hfirst]
  simp
  ring

private lemma fiberConvolution_sum_eq (θ : ℝ) (μ : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) =
      (∑ i ∈ Finset.range (n + 1), μ i) +
        θ * (∑ k ∈ Finset.range n, fiberConvolution θ μ k) := by
  induction n with
  | zero => simp [fiberConvolution_zero]
  | succ n ih =>
      let Uprev := ∑ k ∈ Finset.range n, fiberConvolution θ μ k
      let Un := ∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k
      let Mn := ∑ i ∈ Finset.range (n + 1), μ i
      have hUn : Un = Uprev + fiberConvolution θ μ n := by
        dsimp [Un, Uprev]
        rw [Finset.sum_range_succ]
      have hIh : Un = Mn + θ * Uprev := by
        simpa [Un, Mn, Uprev] using ih
      have hθUn : θ * Un = θ * Uprev + θ * fiberConvolution θ μ n := by
        rw [hUn, mul_add]
      have hUlast :
          (∑ k ∈ Finset.range (n + 1 + 1), fiberConvolution θ μ k) =
            Un + fiberConvolution θ μ (n + 1) := by
        dsimp [Un]
        rw [Finset.sum_range_succ]
      have hMlast :
          (∑ i ∈ Finset.range (n + 1 + 1), μ i) = Mn + μ (n + 1) := by
        dsimp [Mn]
        rw [Finset.sum_range_succ]
      rw [hUlast, fiberConvolution_succ, hMlast]
      change Un + (μ (n + 1) + θ * fiberConvolution θ μ n) =
        Mn + μ (n + 1) + θ * Un
      linear_combination hIh - hθUn

private lemma fiberConvolution_sum_bound {θ : ℝ} {μ : ℕ → ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hμ : ∀ i, 0 ≤ μ i) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k ≤
      2 * ∑ i ∈ Finset.range (n + 1), μ i := by
  induction n with
  | zero =>
      simp [fiberConvolution_zero]
      nlinarith [hμ 0]
  | succ n ih =>
      let Un := ∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k
      let Mn := ∑ i ∈ Finset.range (n + 1), μ i
      have hUn_nonneg : 0 ≤ Un := by
        apply Finset.sum_nonneg
        intro k hk
        apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg (pow_nonneg hθ0 _) (hμ i)
      have hθUn : θ * Un ≤ Mn := by
        calc
          θ * Un ≤ (1 / 2 : ℝ) * Un := mul_le_mul_of_nonneg_right hθ hUn_nonneg
          _ = Un / 2 := by ring
          _ ≤ Mn := by
            have hi : Un ≤ 2 * Mn := by simpa [Un, Mn] using ih
            linarith
      have hMnext :
          (∑ i ∈ Finset.range (n + 1 + 1), μ i) = Mn + μ (n + 1) := by
        dsimp [Mn]
        rw [Finset.sum_range_succ]
      have hMlast : Mn ≤ ∑ i ∈ Finset.range (n + 1 + 1), μ i := by
        rw [hMnext]
        linarith [hμ (n + 1)]
      calc
        (∑ k ∈ Finset.range (n + 1 + 1), fiberConvolution θ μ k) =
            (∑ i ∈ Finset.range (n + 1 + 1), μ i) + θ * Un := by
          simpa [Un, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (fiberConvolution_sum_eq θ μ (n + 1))
        _ ≤ (∑ i ∈ Finset.range (n + 1 + 1), μ i) +
            (∑ i ∈ Finset.range (n + 1 + 1), μ i) := by
          exact add_le_add_right (hθUn.trans hMlast) _
        _ = 2 * ∑ i ∈ Finset.range (n + 1 + 1), μ i := by ring

private lemma fiber_sum_Ico_one_eq_shift {f : ℕ → ℝ} (n : ℕ) :
    (∑ i ∈ Finset.Ico 1 (n + 1), f i) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1 <;> omega

/- Proof sketch. Write `μ = fiberGevreyMajorant ε θ B s r` (`fiberGevreyMajorant_zero`,
`fiberGevreyMajorant_succ`). Nonnegativity by strong induction (coefficients of powers of
polynomials with nonnegative coefficients are nonnegative, `poly_majorant_facts`). For the sums
put `T_n = ∑_{1 ≤ k ≤ n} μ k` and `q_n = ∑_{1 ≤ i ≤ n} C (μ i) X ^ i`; show `T_n ≤ s / 4` by
induction on `n` (`T_0 = 0`). Summing the recursion over `k < n`:
`∑_{k<n} μ k = r + T_{n-1}`; `∑_{k<n} ∑_{i ≤ k} θ ^ (k-i) μ i ≤ 2 (r + T_{n-1})` (`θ ≤ 1/2`,
geometric sum); for `k < n`, `(q_k ^ m).coeff k = (q_{n-1} ^ m).coeff k` (higher monomials do
not affect lower coefficients) and these vanish for `m > k`, so the forcing sums are at most
`∑_m B / s ^ m q_{n-1}(1) ^ m = ∑_m B (T_{n-1} / s) ^ m ≤ 2 B` (`T_{n-1} ≤ s / 2`). Hence
`T_n ≤ ε (3 r + 3 T_{n-1} + 2 B) ≤ ε (3 r + 3 s / 4 + 2 B) ≤ s / 4`. -/
/-- For a small factor `ε` the fiber majorant sequence is nonnegative and its
partial sums from index one are at most `s / 4`. -/
theorem fiberGevreyMajorant_bound {ε θ B s r : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hεs : ε * (3 * r + 3 * (s / 4) + 2 * B) ≤ s / 4) :
    (∀ k, 0 ≤ fiberGevreyMajorant ε θ B s r k) ∧
      ∀ n, ∑ k ∈ Finset.Ico 1 (n + 1), fiberGevreyMajorant ε θ B s r k ≤ s / 4 := by
  set μ := fiberGevreyMajorant ε θ B s r with hμdef
  have hμnn : ∀ k, 0 ≤ μ k := by
    intro k
    exact fiberGevreyMajorant_nonneg hs hB hr hε hθ0 k
  have hμ0 : μ 0 = r := by
    simpa [μ] using fiberGevreyMajorant_zero ε θ B s r
  refine ⟨?_, ?_⟩
  · intro k
    exact hμnn k
  · intro n
    induction n with
    | zero => simp; positivity
    | succ n ih =>
        let T : ℝ := ∑ i ∈ Finset.Ico 1 (n + 1), μ i
        let M : ℝ := ∑ k ∈ Finset.range (n + 1), μ k
        let q : ℝ[X] := fiberPolyTrunc μ n
        let F : ℕ → ℝ := fun k =>
          ∑ m ∈ Finset.range (n + 1), B / s ^ m * ((q ^ m).coeff k)
        have hTle : T ≤ s / 4 := by simpa [T] using ih
        have hTnonneg : 0 ≤ T := by
          apply Finset.sum_nonneg
          intro i hi
          exact hμnn i
        have hM_eq : M = r + T := by
          calc
            M = μ 0 + ∑ k ∈ Finset.range n, μ (k + 1) := by
              dsimp [M]
              rw [Finset.sum_range_succ']
              ring
            _ = r + T := by
              rw [hμ0, ← fiber_sum_Ico_one_eq_shift]
        have hconv :
            (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) ≤ 2 * M := by
          simpa [M] using fiberConvolution_sum_bound hθ0 hθ hμnn n
        have hstep : ∀ k ∈ Finset.range (n + 1),
            μ (k + 1) = ε * (μ k + fiberConvolution θ μ k + F k) := by
          intro k hk
          have hkn : k ≤ n := by
            have hk' := Finset.mem_range.mp hk
            omega
          simpa [μ, q, F, fiberConvolution] using
            (fiberGevreyMajorant_step_eq ε θ B s r n k hkn)
        have hsum_parts :
            (∑ k ∈ Finset.range (n + 1), (μ k + fiberConvolution θ μ k + F k)) =
              M + (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) +
                (∑ k ∈ Finset.range (n + 1), F k) := by
          dsimp [M]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsum_step :
            (∑ k ∈ Finset.range (n + 1), μ (k + 1)) = ε *
              (M + (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) +
                (∑ k ∈ Finset.range (n + 1), F k)) := by
          calc
            (∑ k ∈ Finset.range (n + 1), μ (k + 1)) =
                ∑ k ∈ Finset.range (n + 1), ε *
                  (μ k + fiberConvolution θ μ k + F k) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    rw [hstep k hk]
            _ = ε * ∑ k ∈ Finset.range (n + 1),
                (μ k + fiberConvolution θ μ k + F k) := by rw [← Finset.mul_sum]
            _ = ε * (M + (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) +
                (∑ k ∈ Finset.range (n + 1), F k)) := by rw [hsum_parts]
        have hratio0 : 0 ≤ T / s := div_nonneg hTnonneg hs.le
        have hratio : T / s ≤ 1 / 2 := by
          rw [div_le_iff₀ hs]
          nlinarith [hTle]
        have hgeom := geom_sum_le_two hratio0 hratio n
        have hforce : (∑ k ∈ Finset.range (n + 1), F k) ≤ 2 * B := by
          have hcoeff_factor : ∀ m ∈ Finset.range (n + 1),
              (∑ k ∈ Finset.range (n + 1), B / s ^ m * (q ^ m).coeff k) ≤
                (B / s ^ m) * T ^ m := by
            intro m hm
            have hcoeffsum := fiberPolyTrunc_pow_sum_coeff_le μ hμnn n m
            have hBs : 0 ≤ B / s ^ m := div_nonneg hB (pow_nonneg hs.le m)
            calc
              (∑ k ∈ Finset.range (n + 1), B / s ^ m * (q ^ m).coeff k) =
                  (B / s ^ m) * ∑ k ∈ Finset.range (n + 1), (q ^ m).coeff k := by
                    rw [← Finset.mul_sum]
              _ ≤ (B / s ^ m) * T ^ m := by
                apply mul_le_mul_of_nonneg_left _ hBs
                simpa [q, T] using hcoeffsum
          have hforce_coeff :
              (∑ m ∈ Finset.range (n + 1),
                ∑ k ∈ Finset.range (n + 1), B / s ^ m * (q ^ m).coeff k) ≤
                ∑ m ∈ Finset.range (n + 1), (B / s ^ m) * T ^ m :=
            Finset.sum_le_sum fun m hm => hcoeff_factor m hm
          have hpow_div : ∀ m, (B / s ^ m) * T ^ m = B * (T / s) ^ m := by
            intro m
            rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
          have hforce_geom :
              (∑ m ∈ Finset.range (n + 1), (B / s ^ m) * T ^ m) ≤ 2 * B := by
            calc
              (∑ m ∈ Finset.range (n + 1), (B / s ^ m) * T ^ m) =
                  B * ∑ m ∈ Finset.range (n + 1), (T / s) ^ m := by
                    simp_rw [hpow_div]
                    rw [← Finset.mul_sum]
              _ ≤ 2 * B := by nlinarith [hgeom]
          have hFsum :
              (∑ k ∈ Finset.range (n + 1), F k) =
                ∑ m ∈ Finset.range (n + 1),
                  ∑ k ∈ Finset.range (n + 1), B / s ^ m * (q ^ m).coeff k := by
            dsimp [F]
            exact Finset.sum_comm
          calc
            (∑ k ∈ Finset.range (n + 1), F k) =
                ∑ m ∈ Finset.range (n + 1),
                  ∑ k ∈ Finset.range (n + 1), B / s ^ m * (q ^ m).coeff k := hFsum
            _ ≤ ∑ m ∈ Finset.range (n + 1), (B / s ^ m) * T ^ m := hforce_coeff
            _ ≤ 2 * B := hforce_geom
        have htotal :
            M + (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) +
                (∑ k ∈ Finset.range (n + 1), F k) ≤ 3 * (r + T) + 2 * B := by
          rw [← hM_eq]
          nlinarith [hconv, hforce]
        have htotal' :
            M + (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) +
                (∑ k ∈ Finset.range (n + 1), F k) ≤ 3 * r + 3 * (s / 4) + 2 * B := by
          nlinarith [htotal, hTle]
        have hTnext :
            (∑ k ∈ Finset.Ico 1 (n + 1 + 1), μ k) =
              ∑ k ∈ Finset.range (n + 1), μ (k + 1) := by
          simpa using (fiber_sum_Ico_one_eq_shift (f := μ) (n + 1))
        rw [hTnext]
        calc
          (∑ k ∈ Finset.range (n + 1), μ (k + 1)) = ε *
              (M + (∑ k ∈ Finset.range (n + 1), fiberConvolution θ μ k) +
                (∑ k ∈ Finset.range (n + 1), F k)) := hsum_step
          _ ≤ ε * (3 * r + 3 * (s / 4) + 2 * B) :=
              mul_le_mul_of_nonneg_left htotal' hε
          _ ≤ s / 4 := hεs

end Hilbert16.AdditiveA
