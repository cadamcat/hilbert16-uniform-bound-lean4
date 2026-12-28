import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.Pending.PolyMajorant
/-! # The fiber majorant sequence has bounded partial sums -/

noncomputable section

namespace Hilbert16.AdditiveA

open Polynomial

private theorem coeff_pow_nonneg (P : ℝ[X]) (hP : ∀ n, 0 ≤ P.coeff n) :
    ∀ k n, 0 ≤ (P ^ k).coeff n := by
  intro k
  induction k with
  | zero =>
      intro n
      rw [pow_zero, coeff_one]
      split <;> norm_num
  | succ k ih =>
      intro n
      rw [pow_succ, coeff_mul]
      apply Finset.sum_nonneg
      intro x hx
      exact mul_nonneg (ih x.1) (hP x.2)

private theorem coeff_pow_mono (P Q : ℝ[X])
    (hP : ∀ n, 0 ≤ P.coeff n) (hQ : ∀ n, 0 ≤ Q.coeff n)
    (hPQ : ∀ n, P.coeff n ≤ Q.coeff n) :
    ∀ k n, (P ^ k).coeff n ≤ (Q ^ k).coeff n := by
  intro k
  induction k with
  | zero =>
      intro n
      simp
  | succ k ih =>
      intro n
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_le_sum
      intro x hx
      calc
        (P ^ k).coeff x.1 * P.coeff x.2 ≤ (Q ^ k).coeff x.1 * P.coeff x.2 :=
          mul_le_mul_of_nonneg_right (ih x.1) (hP x.2)
        _ ≤ (Q ^ k).coeff x.1 * Q.coeff x.2 :=
          mul_le_mul_of_nonneg_left (hPQ x.2) (coeff_pow_nonneg Q hQ k x.1)

private theorem majorantPoly_coeff_nonneg (μ : ℕ → ℝ) (m n : ℕ)
    (hμ : ∀ j, j < m → 0 ≤ μ j) : 0 ≤ (majorantPoly μ m).coeff n := by
  simp only [majorantPoly, coeff_add, finsetSum_coeff]
  apply add_nonneg
  · rw [coeff_X]
    split <;> norm_num
  · apply Finset.sum_nonneg
    intro j hj
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : n = j
    · simp [h, hμ j (Finset.mem_Ico.mp hj).2]
    · simp [h]

private theorem majorantPoly_coeff_mono (μ : ℕ → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    {m N : ℕ} (hmN : m ≤ N) (n : ℕ) :
    (majorantPoly μ m).coeff n ≤ (majorantPoly μ N).coeff n := by
  simp only [majorantPoly, coeff_add, finsetSum_coeff]
  have hsum :
      (∑ j ∈ Finset.Ico 2 m, (C (μ j) * X ^ j).coeff n) ≤
        ∑ j ∈ Finset.Ico 2 N, (C (μ j) * X ^ j).coeff n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmN)
    intro j hj hjnot
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : n = j
    · simp [h, hμ j]
    · simp [h]
  simpa [add_comm] using add_le_add_left hsum (X.coeff n)

private theorem sum_coeff_mul_pow_le_eval (Q : ℝ[X]) (hQ : ∀ n, 0 ≤ Q.coeff n)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    (∑ n ∈ Finset.range N, Q.coeff n * r ^ n) ≤ Q.eval r := by
  let d := Q.natDegree + 1
  have hnonneg : ∀ n, 0 ≤ Q.coeff n * r ^ n := fun n =>
    mul_nonneg (hQ n) (pow_nonneg hr n)
  rcases le_total N d with hNd | hdN
  · calc
      (∑ n ∈ Finset.range N, Q.coeff n * r ^ n) ≤
          ∑ n ∈ Finset.range d, Q.coeff n * r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr hNd) (fun n hn hnot => hnonneg n)
      _ = Q.eval r := by
            simpa [d] using (Polynomial.eval_eq_sum_range (p := Q) r).symm
  · have hd : Q.natDegree < N := by dsimp [d] at hdN ⊢; omega
    rw [Polynomial.eval_eq_sum_range' (p := Q) hd r]

private theorem sum_range_eq_base_Ico {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range N, f m) = f 0 + f 1 + ∑ m ∈ Finset.Ico 2 N, f m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
      have hk : 2 ≤ 2 + k := by omega
      have hrange : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [hrange, Finset.sum_range_succ, ih hk]
      rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one hk f]
      ring

private theorem majorantPoly_eval (μ : ℕ → ℝ) (m : ℕ) (r : ℝ) :
    (majorantPoly μ m).eval r = r + ∑ j ∈ Finset.Ico 2 m, μ j * r ^ j := by
  simp [majorantPoly, Polynomial.eval_finsetSum]

private theorem fiberMajorant_zero (K C θ : ℝ) : fiberMajorant K C θ 0 = 0 := by
  unfold fiberMajorant
  rw [strongSeq_eq]
  simp

private theorem fiberMajorant_one (K C θ : ℝ) : fiberMajorant K C θ 1 = 1 := by
  unfold fiberMajorant
  rw [strongSeq_eq]
  simp

private theorem fiberMajorant_rec (K C θ : ℝ) (μ : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hμ : μ = fiberMajorant K C θ) :
    μ m = K * ∑ k ∈ Finset.Icc 2 m,
      C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m := by
  subst μ
  let step : ℕ → (ℕ → ℝ) → ℝ := fun n ν =>
    if n = 0 then 0 else if n = 1 then 1 else
      K * ∑ k ∈ Finset.Icc 2 n, C * θ ^ k * ((majorantPoly ν n) ^ k).coeff n
  change strongSeq 0 step m = _
  rw [strongSeq_eq]
  simp only [step, if_neg (by omega : m ≠ 0), if_neg (by omega : m ≠ 1)]
  have hpoly :
      majorantPoly (fun j => if j < m then strongSeq 0 step j else 0) m =
        majorantPoly (fun j => strongSeq 0 step j) m := by
    unfold majorantPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := (Finset.mem_Ico.mp hj).2
    simp [hjm]
  rw [hpoly]
  have hμ : (fun j => strongSeq 0 step j) = fiberMajorant K C θ := rfl
  rw [hμ]

private theorem partialSum_eq_majorantPoly_eval (μ : ℕ → ℝ) (r : ℝ)
    (hμ0 : μ 0 = 0) (hμ1 : μ 1 = 1) {N : ℕ} (hN : 2 ≤ N) :
    (∑ m ∈ Finset.range N, μ m * r ^ m) = (majorantPoly μ N).eval r := by
  rw [sum_range_eq_base_Ico hN (fun m => μ m * r ^ m)]
  rw [majorantPoly_eval]
  simp [hμ0, hμ1]

private theorem finite_geometric_tail_bound (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 4 / 5)
    {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ Finset.Icc 2 N, q ^ k) ≤ 5 * q ^ 2 := by
  have hqne : q ≠ 1 := by linarith
  have hden : 0 < 1 - q := by linarith
  have hset : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext k
    simp
  have hsum :
      (∑ k ∈ Finset.Icc 2 N, q ^ k) = (q ^ 2 - q ^ (N + 1)) / (1 - q) := by
    rw [hset, geom_sum_Ico' hqne (by omega : 2 ≤ N + 1)]
  calc
    (∑ k ∈ Finset.Icc 2 N, q ^ k) = (q ^ 2 - q ^ (N + 1)) / (1 - q) := hsum
    _ ≤ q ^ 2 / (1 - q) :=
      div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq0 (N + 1)]) hden.le
    _ ≤ 5 * q ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [mul_nonneg (sq_nonneg q) (by nlinarith : 0 ≤ 4 - 5 * q)]

private theorem power_partial_eval_le (Q : ℝ[X]) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (r : ℝ) (hr : 0 ≤ r) {N : ℕ} (k : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, (Q ^ k).coeff m * r ^ m) ≤ (Q.eval r) ^ k := by
  have hsubset : Finset.Icc 2 N ⊆ Finset.range (N + 1) := by
    intro m hm
    simp
    exact (Finset.mem_Icc.mp hm).2
  have hcoeff : ∀ m, 0 ≤ (Q ^ k).coeff m := coeff_pow_nonneg Q hQ k
  calc
    (∑ m ∈ Finset.Icc 2 N, (Q ^ k).coeff m * r ^ m) ≤
        ∑ m ∈ Finset.range (N + 1), (Q ^ k).coeff m * r ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun m hm hnot => mul_nonneg (hcoeff m) (pow_nonneg hr m))
    _ ≤ (Q ^ k).eval r := sum_coeff_mul_pow_le_eval (Q ^ k) hcoeff r hr (N + 1)
    _ = (Q.eval r) ^ k := by simp

private theorem fiberMajorant_partial_step (K C θ r : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (μ : ℕ → ℝ) (hμ : ∀ m, 0 ≤ μ m)
    (hrec : ∀ m, 2 ≤ m → μ m = K * ∑ k ∈ Finset.Icc 2 m,
      C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m)
    {N : ℕ} :
    (∑ m ∈ Finset.Icc 2 N, μ m * r ^ m) ≤
      K * C * ∑ k ∈ Finset.Icc 2 N, (θ * (majorantPoly μ N).eval r) ^ k := by
  let A := Finset.Icc 2 N
  let Q := majorantPoly μ N
  have hQcoeff : ∀ j, 0 ≤ Q.coeff j := by
    intro j
    exact majorantPoly_coeff_nonneg μ N j (fun i hi => hμ i)
  have hterms :
      (∑ m ∈ A, μ m * r ^ m) ≤
        ∑ m ∈ A, K * ∑ k ∈ A,
          C * θ ^ k * (Q ^ k).coeff m * r ^ m := by
    apply Finset.sum_le_sum
    intro m hm
    have hmIcc := Finset.mem_Icc.mp (by simpa [A] using hm)
    have hmlo : 2 ≤ m := hmIcc.1
    have hmhi : m ≤ N := hmIcc.2
    have hrecM := hrec m hmlo
    have hPcoeff : ∀ j, 0 ≤ (majorantPoly μ m).coeff j := by
      intro j
      exact majorantPoly_coeff_nonneg μ m j (fun i hi => hμ i)
    have hcoeffMono : ∀ k,
        ((majorantPoly μ m) ^ k).coeff m ≤ (Q ^ k).coeff m := by
      intro k
      apply coeff_pow_mono (majorantPoly μ m) Q hPcoeff hQcoeff
      · intro j
        dsimp [Q]
        exact majorantPoly_coeff_mono μ hμ hmhi j
    have hsmall :
        (∑ k ∈ Finset.Icc 2 m,
          C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m * r ^ m) ≤
        ∑ k ∈ Finset.Icc 2 m, C * θ ^ k * (Q ^ k).coeff m * r ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      have hfactor : 0 ≤ C * θ ^ k * r ^ m :=
        mul_nonneg (mul_nonneg hC (pow_nonneg hθ k)) (pow_nonneg hr m)
      calc
        C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m * r ^ m =
            (C * θ ^ k * r ^ m) * ((majorantPoly μ m) ^ k).coeff m := by ring
        _ ≤ (C * θ ^ k * r ^ m) * (Q ^ k).coeff m :=
          mul_le_mul_of_nonneg_left (hcoeffMono k) hfactor
        _ = C * θ ^ k * (Q ^ k).coeff m * r ^ m := by ring
    have hlarge :
        (∑ k ∈ Finset.Icc 2 m, C * θ ^ k * (Q ^ k).coeff m * r ^ m) ≤
          ∑ k ∈ A, C * θ ^ k * (Q ^ k).coeff m * r ^ m := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmhi)
      intro k hk hkn
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hC (pow_nonneg hθ k))
          (coeff_pow_nonneg Q hQcoeff k m)) (pow_nonneg hr m)
    calc
      μ m * r ^ m = (K * ∑ k ∈ Finset.Icc 2 m,
          C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m) * r ^ m := by rw [hrecM]
      _ = K * ((∑ k ∈ Finset.Icc 2 m,
          C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m) * r ^ m) := by ring
      _ = K * ∑ k ∈ Finset.Icc 2 m,
          C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m * r ^ m := by rw [Finset.sum_mul]
      _ ≤ K * ∑ k ∈ Finset.Icc 2 m,
          C * θ ^ k * (Q ^ k).coeff m * r ^ m := mul_le_mul_of_nonneg_left hsmall hK
      _ ≤ K * ∑ k ∈ A, C * θ ^ k * (Q ^ k).coeff m * r ^ m :=
        mul_le_mul_of_nonneg_left hlarge hK
  let f : ℕ → ℕ → ℝ := fun m k => C * θ ^ k * (Q ^ k).coeff m * r ^ m
  have hpartial : ∀ k ∈ A,
      (∑ m ∈ A, f m k) ≤ C * θ ^ k * (Q.eval r) ^ k := by
    intro k hk
    have hfactor :
        (∑ m ∈ A, f m k) = C * θ ^ k *
          (∑ m ∈ A, (Q ^ k).coeff m * r ^ m) := by
      calc
        (∑ m ∈ A, f m k) =
            ∑ m ∈ A, (C * θ ^ k) * ((Q ^ k).coeff m * r ^ m) := by
              apply Finset.sum_congr rfl
              intro m hm
              dsimp [f]
              ring
        _ = C * θ ^ k * (∑ m ∈ A, (Q ^ k).coeff m * r ^ m) := by rw [Finset.mul_sum]
    calc
      (∑ m ∈ A, f m k) = C * θ ^ k *
          (∑ m ∈ A, (Q ^ k).coeff m * r ^ m) := hfactor
      _ ≤ C * θ ^ k * (Q.eval r) ^ k :=
        mul_le_mul_of_nonneg_left
          (power_partial_eval_le Q hQcoeff r hr k)
          (mul_nonneg hC (pow_nonneg hθ k))
  have hdouble :
      (∑ m ∈ A, ∑ k ∈ A, f m k) ≤ C * ∑ k ∈ A, (θ * Q.eval r) ^ k := by
    calc
      (∑ m ∈ A, ∑ k ∈ A, f m k) = ∑ k ∈ A, ∑ m ∈ A, f m k := Finset.sum_comm
      _ ≤ ∑ k ∈ A, C * θ ^ k * (Q.eval r) ^ k := Finset.sum_le_sum (by
        intro k hk
        exact hpartial k hk)
      _ = C * ∑ k ∈ A, (θ * Q.eval r) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_pow]
        ring
  calc
    (∑ m ∈ A, μ m * r ^ m) ≤ ∑ m ∈ A, K * ∑ k ∈ A,
        C * θ ^ k * (Q ^ k).coeff m * r ^ m := hterms
    _ = K * ∑ m ∈ A, ∑ k ∈ A, C * θ ^ k * (Q ^ k).coeff m * r ^ m := by
      rw [Finset.mul_sum]
    _ ≤ K * (C * ∑ k ∈ A, (θ * Q.eval r) ^ k) :=
      mul_le_mul_of_nonneg_left hdouble hK
    _ = K * C * ∑ k ∈ A, (θ * Q.eval r) ^ k := by ring

/- Proof sketch. `strongSeq_eq` gives the initial values and recursion; the truncated polynomial agrees
with the full majorant through the current degree. Coefficient nonnegativity and monotonicity of
powers follow by induction from `coeff_mul`. For the partial-sum induction, evaluation of the
degree-`N` majorant equals the partial sum through `N - 1`. Summing the recursion and bounding the
coefficient sums by evaluations of powers gives a geometric tail with ratio at most `4/5`, bounded
by `5 (θ y)^2`; the supersolution hypothesis closes the induction. -/
/-- The majorant sequence of the fiber recursion: its basic values, nonnegativity, the
recursion, and the bound of its partial sums at a radius for which the majorant equation has
a supersolution. Source: `06-additive.tex:236–245,356–364`. -/
theorem fiberMajorant_facts {K C θ r y : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hr : 0 ≤ r) (hry : r ≤ y) (hθy : θ * y ≤ 4 / 5) (hy : r + 5 * K * C * (θ * y) ^ 2 ≤ y) :
    (∀ m, 0 ≤ fiberMajorant K C θ m) ∧ fiberMajorant K C θ 0 = 0 ∧ fiberMajorant K C θ 1 = 1 ∧
      (∀ m, 2 ≤ m → fiberMajorant K C θ m = K * ∑ k ∈ Finset.Icc 2 m,
        C * θ ^ k * ((majorantPoly (fiberMajorant K C θ) m) ^ k).coeff m) ∧
      ∀ N, ∑ m ∈ Finset.range N, fiberMajorant K C θ m * r ^ m ≤ y := by
  let μ := fiberMajorant K C θ
  have hμ0 : μ 0 = 0 := by simpa [μ] using fiberMajorant_zero K C θ
  have hμ1 : μ 1 = 1 := by simpa [μ] using fiberMajorant_one K C θ
  have hrec : ∀ m, 2 ≤ m → μ m = K * ∑ k ∈ Finset.Icc 2 m,
      C * θ ^ k * ((majorantPoly μ m) ^ k).coeff m := by
    intro m hm
    exact fiberMajorant_rec K C θ μ m hm rfl
  have hμ_nonneg : ∀ m, 0 ≤ μ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm0 : m = 0
        · subst m
          rw [hμ0]
        · by_cases hm1 : m = 1
          · subst m
            rw [hμ1]
            exact zero_le_one
          · have hm2 : 2 ≤ m := by omega
            rw [hrec m hm2]
            apply mul_nonneg hK
            apply Finset.sum_nonneg
            intro k hk
            apply mul_nonneg
            · exact mul_nonneg hC (pow_nonneg hθ k)
            · exact coeff_pow_nonneg (majorantPoly μ m)
                (fun j => majorantPoly_coeff_nonneg μ m j
                  (fun i hi => ih i (by omega))) k m
  have hy0 : 0 ≤ y := hr.trans hry
  have hpartial : ∀ N, (∑ m ∈ Finset.range N, μ m * r ^ m) ≤ y := by
    intro N
    induction N with
    | zero =>
        simpa [hμ0] using hy0
    | succ N ih =>
        by_cases hN0 : N = 0
        · subst N
          simpa [hμ0] using hy0
        · by_cases hN1 : N = 1
          · subst N
            simpa [Finset.sum_range_succ, hμ0, hμ1] using hry
          · have hN : 2 ≤ N := by omega
            let Q := majorantPoly μ N
            have hQcoeff : ∀ j, 0 ≤ Q.coeff j := by
              intro j
              exact majorantPoly_coeff_nonneg μ N j (fun i hi => hμ_nonneg i)
            have hQeval_eq := partialSum_eq_majorantPoly_eval μ r hμ0 hμ1 hN
            have hQeval_le : Q.eval r ≤ y := by
              calc
                Q.eval r = ∑ m ∈ Finset.range N, μ m * r ^ m := by
                  simpa [Q] using hQeval_eq.symm
                _ ≤ y := ih
            have hQeval_nonneg : 0 ≤ Q.eval r := by
              rw [← hQeval_eq]
              apply Finset.sum_nonneg
              intro m hm
              exact mul_nonneg (hμ_nonneg m) (pow_nonneg hr m)
            have hq0 : 0 ≤ θ * Q.eval r := mul_nonneg hθ hQeval_nonneg
            have hθy0 : 0 ≤ θ * y := mul_nonneg hθ hy0
            have hqle : θ * Q.eval r ≤ θ * y :=
              mul_le_mul_of_nonneg_left hQeval_le hθ
            have hqtop : θ * Q.eval r ≤ 4 / 5 := hqle.trans hθy
            have hdecomp :
                (∑ m ∈ Finset.range (N + 1), μ m * r ^ m) =
                  r + ∑ m ∈ Finset.Icc 2 N, μ m * r ^ m := by
              have hIco : Finset.Ico 2 (N + 1) = Finset.Icc 2 N := by
                ext m
                simp
              rw [sum_range_eq_base_Ico (by omega : 2 ≤ N + 1)
                (fun m => μ m * r ^ m), hIco]
              simp [hμ0, hμ1]
            have hstep := fiberMajorant_partial_step K C θ r hK hC hθ hr
              μ hμ_nonneg hrec (N := N)
            have hscale :
                K * C * ∑ k ∈ Finset.Icc 2 N, (θ * Q.eval r) ^ k ≤
                  5 * K * C * (θ * y) ^ 2 := by
              have hgeom := finite_geometric_tail_bound (θ * Q.eval r) hq0 hqtop hN
              have hpow : (θ * Q.eval r) ^ 2 ≤ (θ * y) ^ 2 :=
                pow_le_pow_left₀ hq0 hqle 2
              calc
                K * C * ∑ k ∈ Finset.Icc 2 N, (θ * Q.eval r) ^ k ≤
                    K * C * (5 * (θ * Q.eval r) ^ 2) :=
                  mul_le_mul_of_nonneg_left hgeom (mul_nonneg hK hC)
                _ = 5 * K * C * (θ * Q.eval r) ^ 2 := by ring
                _ ≤ 5 * K * C * (θ * y) ^ 2 :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
            calc
              (∑ m ∈ Finset.range (N + 1), μ m * r ^ m) =
                  r + ∑ m ∈ Finset.Icc 2 N, μ m * r ^ m := hdecomp
              _ ≤ r + K * C * ∑ k ∈ Finset.Icc 2 N, (θ * Q.eval r) ^ k := by
                have hstepQ :
                    (∑ m ∈ Finset.Icc 2 N, μ m * r ^ m) ≤
                      K * C * ∑ k ∈ Finset.Icc 2 N, (θ * Q.eval r) ^ k := by
                  simpa [Q] using hstep
                simpa [add_comm] using add_le_add_left hstepQ r
              _ ≤ r + 5 * K * C * (θ * y) ^ 2 := by
                simpa [add_comm] using add_le_add_left hscale r
              _ ≤ y := hy
  exact ⟨hμ_nonneg, hμ0, hμ1, hrec, hpartial⟩

end Hilbert16.AdditiveA
