import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-!
# Taylor remainder bound on a segment inside an open set of analyticity

Source: `05-elimination.tex:776–790`.
-/

noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Set

/-- Ordered Taylor bound: `a ≤ c`, remainder measured by `(c - a)` rather than `|c - a|`. -/
private lemma taylor_bound_Icc {f : ℝ → ℝ} {U : Set ℝ}
    (hf : AnalyticOnNhd ℝ f U) (N : ℕ) {a c K : ℝ} (hac : a ≤ c) (hseg : Icc a c ⊆ U)
    (hK : ∀ y ∈ Icc a c, |iteratedDeriv (N + 1) f y| ≤ K) :
    |f c - ∑ j ∈ Finset.range (N + 1),
        iteratedDeriv j f a * (c - a) ^ j / (j.factorial : ℝ)| ≤
      K * (c - a) ^ (N + 1) / (N.factorial : ℝ) := by
  rcases lt_or_eq_of_le hac with hlt | rfl
  · have hcont : ContDiffOn ℝ (N + 1) f (Icc a c) :=
      (hf.mono hseg).contDiffOn_of_completeSpace
    have hEq (j : ℕ) {y : ℝ} (hy : y ∈ Icc a c) :
        iteratedDerivWithin j f (Icc a c) y = iteratedDeriv j f y :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
        ((hf y (hseg hy)).contDiffAt) hy
    have hbound : ∀ y ∈ Icc a c, ‖iteratedDerivWithin (N + 1) f (Icc a c) y‖ ≤ K := by
      intro y hy
      rw [hEq (N + 1) hy, Real.norm_eq_abs]
      exact hK y hy
    have hpoly :
        taylorWithinEval f N (Icc a c) a c =
          ∑ j ∈ Finset.range (N + 1),
            iteratedDeriv j f a * (c - a) ^ j / (j.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hEq j (left_mem_Icc.mpr hac), smul_eq_mul, div_eq_mul_inv, mul_rotate,
        mul_comm ((c - a) ^ j)]
    have h := taylor_mean_remainder_bound (hab := hac) (hf := hcont)
      (hx := right_mem_Icc.mpr hac) (hC := hbound)
    rw [hpoly, Real.norm_eq_abs] at h
    exact h
  · have hsum :
        (∑ j ∈ Finset.range (N + 1),
          iteratedDeriv j f a * (a - a) ^ j / (j.factorial : ℝ)) = f a := by
      rw [Finset.sum_range_succ']
      simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one, sub_self]
      rw [add_eq_right]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zero_pow (Nat.succ_ne_zero i), mul_zero, zero_div]
    rw [hsum]
    apply le_of_eq
    simp only [sub_self, abs_zero, zero_pow (Nat.succ_ne_zero N), mul_zero, zero_div]

/- Proof sketch. Case `a ≤ c`: `taylor_mean_remainder_bound` on `Icc a c = uIcc a c` with
`AnalyticOnNhd.contDiffOn` (restricted to `Icc a c ⊆ U`); on the interior and at the endpoints
`iteratedDerivWithin j f (Icc a c) = iteratedDeriv j f` because `f` is analytic on the open
`U ⊇ Icc a c` (`iteratedDerivWithin_eq_iteratedDeriv` with `uniqueDiffOn_Icc`, `a < c`; the case
`a = c` is trivial), so `taylorWithinEval f N (Icc a c) a c` is the displayed sum
(`taylor_within_apply`). Case `c < a`: apply the first case to `f ∘ Neg.neg` at `-a ≤ -c`
(`iteratedDeriv_comp_neg`), the signs `(-1)^j` cancel against `(c - a)^j`. -/
theorem taylor_bound_uIcc {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (N : ℕ) {a c K : ℝ} (hseg : uIcc a c ⊆ U)
    (hK : ∀ y ∈ uIcc a c, |iteratedDeriv (N + 1) f y| ≤ K) :
    |f c - ∑ j ∈ Finset.range (N + 1), iteratedDeriv j f a * (c - a) ^ j / (j.factorial : ℝ)| ≤
      K * |c - a| ^ (N + 1) / (N.factorial : ℝ) := by
  rcases lt_or_ge c a with hca | hac
  · -- Reflect the segment so the base point sits on the left.
    let negFun : ℝ → ℝ := fun t => -t
    let g : ℝ → ℝ := f ∘ negFun
    let V : Set ℝ := negFun ⁻¹' U
    have hV : IsOpen V := IsOpen.preimage continuous_neg hU
    have hneg : AnalyticOnNhd ℝ negFun V := by
      have hfun : -(fun t : ℝ => t) = negFun := by
        funext t
        simp [negFun]
      rw [← hfun]
      exact ((analyticOnNhd_id : AnalyticOnNhd ℝ (fun t : ℝ => t) Set.univ).neg).mono
        (subset_univ _)
    have hg : AnalyticOnNhd ℝ g V := hf.comp hneg fun _ hx => hx
    have hmem {y : ℝ} (hy : y ∈ Icc (-a) (-c)) : -y ∈ uIcc a c := by
      rw [uIcc_of_gt hca]
      exact ⟨by simpa using neg_le_neg hy.2, by simpa using neg_le_neg hy.1⟩
    have hseg' : Icc (-a) (-c) ⊆ V := fun y hy => hseg (hmem hy)
    have hg_eq : g = fun x => f (-x) := by
      funext x
      simp [g, negFun]
    have hderiv (j : ℕ) (y : ℝ) :
        iteratedDeriv j g y = (-1 : ℝ) ^ j * iteratedDeriv j f (-y) := by
      rw [hg_eq]
      simpa [smul_eq_mul] using iteratedDeriv_comp_neg j f y
    have hK' : ∀ y ∈ Icc (-a) (-c), |iteratedDeriv (N + 1) g y| ≤ K := by
      intro y hy
      rw [hderiv (N + 1) y, abs_mul, abs_neg_one_pow, one_mul]
      exact hK (-y) (hmem hy)
    have h := taylor_bound_Icc hg N (neg_le_neg hca.le) hseg' hK'
    have hterm (j : ℕ) :
        iteratedDeriv j g (-a) * ((-c) - (-a)) ^ j / (j.factorial : ℝ) =
          iteratedDeriv j f a * (c - a) ^ j / (j.factorial : ℝ) := by
      have hsign : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      have hsub : (-c) - (-a) = -(c - a) := by
        rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub]
      rw [hderiv j (-a), hsub, neg_neg, neg_pow (c - a) j, div_eq_mul_inv, div_eq_mul_inv,
        mul_mul_mul_comm, hsign, one_mul]
    have hsum :
        ∑ j ∈ Finset.range (N + 1),
            iteratedDeriv j g (-a) * ((-c) - (-a)) ^ j / (j.factorial : ℝ) =
          ∑ j ∈ Finset.range (N + 1),
            iteratedDeriv j f a * (c - a) ^ j / (j.factorial : ℝ) :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [show g (-c) = f c by simp [g, negFun], hsum] at h
    have hbase : (-c) - (-a) = |c - a| := by
      rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← abs_of_pos (sub_pos.mpr hca),
        abs_sub_comm]
    rw [hbase] at h
    exact h
  · rw [uIcc_of_le hac] at hseg hK
    simpa [abs_of_nonneg (sub_nonneg.mpr hac)] using taylor_bound_Icc hf N hac hseg hK

end Hilbert16.EliminationCenterPackages
