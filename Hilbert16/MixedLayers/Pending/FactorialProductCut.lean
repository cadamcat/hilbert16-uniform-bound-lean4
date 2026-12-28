import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Multiplied form of the rank-split factorial estimate: after multiplying by `r!`, the
product of `r + 1` factors is bounded by `C ^ d * d! * K ^ (r + 1)`. -/
private lemma factorial_product_of_rank_bounds_aux (d : ℕ) (hd : 1 ≤ d) (C K : ℝ)
    (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∀ (r : ℕ) (f : Fin (r + 1) → ℝ), (∀ j : Fin (r + 1), 0 ≤ f j) →
      (∀ j : Fin (r + 1), f j ≤ C) →
      (∀ j : Fin (r + 1), d ≤ j.val → (j : ℝ) * f j ≤ K) →
      (r.factorial : ℝ) * ∏ j, f j ≤ C ^ d * (d.factorial : ℝ) * K ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro f hf hglobal hhigh
    have h0 : (∏ j : Fin 1, f j) = f 0 := by simp
    rw [h0, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hCd : C ≤ C ^ d := by
      calc C = C ^ 1 := (pow_one C).symm
        _ ≤ C ^ d := pow_le_pow_right₀ hC hd
    have hd1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by
      have h1 : 1 ≤ d.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d)
      exact_mod_cast h1
    have hK' : K ^ (0 + 1) = K := pow_one K
    rw [hK']
    calc f 0 ≤ C := hglobal 0
      _ ≤ C ^ d := hCd
      _ ≤ C ^ d * (d.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hd1
      _ ≤ C ^ d * (d.factorial : ℝ) * K := le_mul_of_one_le_right (by positivity) hK
  | succ r ih =>
    intro f hf hglobal hhigh
    by_cases hd' : d ≤ r + 1
    · -- the new last index lies above the cutoff `d`
      rw [Fin.prod_univ_castSucc]
      set P : ℝ := ∏ j : Fin (r + 1), f (Fin.castSucc j) with hP
      have hih : (r.factorial : ℝ) * P ≤ C ^ d * (d.factorial : ℝ) * K ^ (r + 1) :=
        ih (fun j => f (Fin.castSucc j)) (fun j => hf _) (fun j => hglobal _)
          (fun j hj => hhigh (Fin.castSucc j) hj)
      have hflast : (r + 1 : ℝ) * f (Fin.last (r + 1)) ≤ K := by
        have h := hhigh (Fin.last (r + 1)) hd'
        simpa using h
      have hflast_nonneg : 0 ≤ f (Fin.last (r + 1)) := hf _
      have hrhs : 0 ≤ C ^ d * (d.factorial : ℝ) * K ^ (r + 1) := by positivity
      have hstep : ((r.factorial : ℝ) * P) * ((r + 1 : ℝ) * f (Fin.last (r + 1))) ≤
          (C ^ d * (d.factorial : ℝ) * K ^ (r + 1)) * K :=
        mul_le_mul hih hflast (by positivity) hrhs
      have hfac : ((r + 1).factorial : ℝ) = (r + 1 : ℝ) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have heq : ((r.factorial : ℝ) * P) * ((r + 1 : ℝ) * f (Fin.last (r + 1))) =
          ((r + 1).factorial : ℝ) * (P * f (Fin.last (r + 1))) := by
        rw [hfac]
        ring
      have heq2 : (C ^ d * (d.factorial : ℝ) * K ^ (r + 1)) * K =
          C ^ d * (d.factorial : ℝ) * K ^ (r + 2) := by
        rw [pow_succ]
        ring
      rw [← heq, ← heq2]
      exact hstep
    · -- every index is below the cutoff `d`
      have hlt : r + 1 < d := Nat.lt_of_not_le hd'
      have hprod : ∏ j : Fin (r + 2), f j ≤ C ^ (r + 2) := by
        calc ∏ j : Fin (r + 2), f j ≤ ∏ _j : Fin (r + 2), C :=
              Finset.prod_le_prod₀ (fun j _ => hf j) (fun j _ => hglobal j)
          _ = C ^ (r + 2) := by simp
      have hfac : ((r + 1).factorial : ℝ) ≤ (d.factorial : ℝ) := by
        have h := Nat.factorial_le (by omega : r + 1 ≤ d)
        exact_mod_cast h
      have hpow : C ^ (r + 2) ≤ C ^ d := pow_le_pow_right₀ hC (by omega)
      have hfac_nonneg : (0 : ℝ) ≤ ((r + 1).factorial : ℝ) := by positivity
      calc ((r + 1).factorial : ℝ) * ∏ j : Fin (r + 2), f j
          ≤ ((r + 1).factorial : ℝ) * C ^ (r + 2) :=
            mul_le_mul_of_nonneg_left hprod hfac_nonneg
        _ ≤ (d.factorial : ℝ) * C ^ d :=
            mul_le_mul hfac hpow (pow_nonneg (le_trans zero_le_one hC) _) (by positivity)
        _ = C ^ d * (d.factorial : ℝ) := by ring
        _ ≤ C ^ d * (d.factorial : ℝ) * K ^ (r + 2) :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)

/-- Source: `08-mixed.tex:345–358,546–565`.

Prove the estimate after multiplication by r!. Induct on r and split at d. Below d use the global C bound and r!<=d!; from rank d onward the new last factor is paid by r*f_last<=K and factorial_succ. Fin.prod_univ_castSucc splits off the last factor. Constants: d>=1, C>=1, K>=1; finitely many weak factors cost C^d*d!, the exponential base is exactly K. -/
theorem factorial_product_of_rank_bounds (d : ℕ) (hd : 1 ≤ d) (C K : ℝ)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (r : ℕ) (f : Fin (r + 1) → ℝ)
    (hf : ∀ j : Fin (r + 1), 0 ≤ f j) (hglobal : ∀ j : Fin (r + 1), f j ≤ C)
    (hhigh : ∀ j : Fin (r + 1), d ≤ j.val → (j : ℝ) * f j ≤ K) :
    ∏ j, f j ≤ C ^ d * (d.factorial : ℝ) * (K ^ (r + 1) / (r.factorial : ℝ)) := by
  have haux := factorial_product_of_rank_bounds_aux d hd C K hC hK r f hf hglobal hhigh
  have hpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hEq : C ^ d * (d.factorial : ℝ) * (K ^ (r + 1) / (r.factorial : ℝ)) =
      (C ^ d * (d.factorial : ℝ) * K ^ (r + 1)) / (r.factorial : ℝ) := by
    rw [mul_div_assoc]
  rw [hEq, le_div_iff₀ hpos]
  simpa [mul_comm] using haux

end Hilbert16.MixedLayers
