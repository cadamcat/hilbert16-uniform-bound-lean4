import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinBumpDerivatives
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
/-! # Iterated derivatives of bin sums on a fixed window -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- On `U`, `binWindow_eq_sum_of_motion` identifies the sum with four
smooth products. Apply `exists_binWeight_iteratedFDeriv_bound` to each
weight and `exists_iteratedFDeriv_mul_geometric_bound` to each product.
Differentiate the finite sum, use the triangle inequality and its card
four, and transfer derivatives through equality on the open set.
Take `C := 4 * Cweight * Cproduct`.
Source: `06-additive.tex:1436–1450`; `04-calculus.tex:90–109,280–313`. -/
theorem exists_binWindow_iteratedFDeriv_bound (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (d : ℕ) (U : Set (ComplexSpace d)) (L : ComplexSpace d → ℝ)
        (term : ℤ → ComplexSpace d → ℂ) (x : ComplexSpace d) (M D : ℝ),
        IsOpen U → x ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) L U → 0 ≤ M → 1 ≤ D →
        (∀ y ∈ U, |L y - L x| < 1 / 2) →
        (∀ r : ℕ, 1 ≤ r → r ≤ N → ‖iteratedFDeriv ℝ r L x‖ ≤ D ^ r) →
        (∀ p ∈ Finset.Icc (⌊L x⌋ - 1) (⌊L x⌋ + 2),
          ContDiffOn ℝ (⊤ : ℕ∞) (term p) U ∧
            ∀ r : ℕ, r ≤ N → ‖iteratedFDeriv ℝ r (term p) x‖ ≤ M * D ^ r) →
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) U ∧
          ∀ r : ℕ, r ≤ N →
            ‖iteratedFDeriv ℝ r
              (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) x‖ ≤ C * M * D ^ r := by
  obtain ⟨B, hB1, hB⟩ := binBump_exists_bound_iteratedFDeriv N
  have hB0 : (0 : ℝ) ≤ B := le_trans zero_le_one hB1
  refine ⟨4 * (2 : ℝ) ^ N * (N.factorial : ℝ) * B, ?_, ?_⟩
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hf : (1 : ℝ) ≤ (N.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hA : (1 : ℝ) ≤ (2 : ℝ) ^ N * (N.factorial : ℝ) :=
      one_le_mul_of_one_le_of_one_le h2 hf
    have hA' : (1 : ℝ) ≤ (2 : ℝ) ^ N * (N.factorial : ℝ) * B :=
      one_le_mul_of_one_le_of_one_le hA hB1
    have h4 : (4 : ℝ) * (2 : ℝ) ^ N * (N.factorial : ℝ) * B =
        4 * ((2 : ℝ) ^ N * (N.factorial : ℝ) * B) := by ring
    rw [h4]
    linarith
  · intro d U L term x M D hU hx hL hM hD1 hmotion hLder hterm
    have hD0 : 0 ≤ D := le_trans zero_le_one hD1
    let p₀ : ℤ := ⌊L x⌋
    let S : Finset ℤ := Finset.Icc (p₀ - 1) (p₀ + 2)
    -- On `U` the sum is the fixed four-term sum over `S`.
    have heq_on : ∀ y ∈ U,
        (∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) =
          ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y := by
      intro y hy
      obtain ⟨hs1, hs2⟩ := abs_lt.mp (hmotion y hy)
      have hfloor : (p₀ : ℝ) ≤ L x := Int.floor_le (L x)
      have hceil : L x < (p₀ : ℝ) + 1 := Int.lt_floor_add_one (L x)
      have hlow : (p₀ : ℝ) - 1 / 2 < L y := by linarith
      have hhigh : L y < (p₀ : ℝ) + 3 / 2 := by linarith
      rw [finsum_eq_sum_of_support_subset (s := S)]
      intro p hp
      rw [Function.mem_support] at hp
      by_contra hnot
      rw [binBump_eq_zero_outside_window hlow hhigh hnot, Complex.ofReal_zero, zero_mul] at hp
      exact hp rfl
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_binBump (⊤ : ℕ∞))
    have hweight_cd (p : ℤ) :
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U :=
      hg.comp_contDiffOn (hL.sub contDiffOn_const)
    have hterm_cd (p : ℤ) (hp : p ∈ S) : ContDiffOn ℝ (⊤ : ℕ∞) (term p) U :=
      (hterm p (by simpa [S, p₀] using hp)).1
    have hprod_cd (p : ℤ) (hp : p ∈ S) :
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) U :=
      (hweight_cd p).mul (hterm_cd p hp)
    have hsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) U :=
      ContDiffOn.sum fun p hp => hprod_cd p hp
    have hfinsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) U :=
      hsum_cd.congr heq_on
    -- Derivatives of the shifted outer coordinate `L - p`.
    have hshift (p : ℤ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i (fun y => L y - (p : ℝ)) U x‖ ≤ D ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hU hx]
      have hLAt : ContDiffAt ℝ i L x :=
        (hL.contDiffAt (hU.mem_nhds hx)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))
      have hCAt : ContDiffAt ℝ i (fun _ : ComplexSpace d => (p : ℝ)) x := contDiffAt_const
      have hfun : (fun y => L y - (p : ℝ)) =
          (fun y => L y) - fun _ : ComplexSpace d => (p : ℝ) := by
        ext; rfl
      rw [hfun, iteratedFDeriv_sub_apply hLAt hCAt]
      have hzero : iteratedFDeriv ℝ i (fun _ : ComplexSpace d => (p : ℝ)) x = 0 := by
        simpa using congrFun (iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp hi1) (p : ℝ)) x
      rw [hzero, sub_zero]
      exact hLder i hi1 hi
    -- Derivatives of each bin weight.
    have hweight (p : ℤ) (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U x‖
          ≤ (i.factorial : ℝ) * B * D ^ i := by
      have hg' : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : ℝ => (binBump v : ℂ)) (Set.univ : Set ℝ) :=
        hg.contDiffOn
      have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ)
        (g := fun v : ℝ => (binBump v : ℂ)) (f := fun y => L y - (p : ℝ))
        (n := i) (s := U) (t := (Set.univ : Set ℝ)) (x := x)
        hg' (hL.sub contDiffOn_const) (by simp)
        uniqueDiffOn_univ hU.uniqueDiffOn (by simp) hx
        (C := B) (D := D)
        (fun j hj => by
          rw [iteratedFDerivWithin_univ]
          exact hB j (hj.trans hi) (L x - (p : ℝ)))
        (fun j hj1 hj => hshift p j hj1 (hj.trans hi))
      exact hcomp
    have hterm_le (p : ℤ) (hp : p ∈ S) (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDerivWithin ℝ i (term p) U x‖ ≤ M * D ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hU hx]
      exact (hterm p (by simpa [S, p₀] using hp)).2 i hi
    -- Leibniz bound for one summand, of order `n ≤ N`.
    have hprod (p : ℤ) (hp : p ∈ S) (n : ℕ) (hn : n ≤ N) :
        ‖iteratedFDerivWithin ℝ n (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) U x‖
          ≤ (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
      have hmul := norm_iteratedFDerivWithin_mul_le (hweight_cd p) (hterm_cd p hp)
        hU.uniqueDiffOn hx (n := n) (by simp)
      have hB0' : 0 ≤ B := hB0
      calc
        ‖iteratedFDerivWithin ℝ n (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) U x‖
            ≤ ∑ i ∈ Finset.range (n + 1),
                (n.choose i : ℝ) *
                  ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U x‖ *
                  ‖iteratedFDerivWithin ℝ (n - i) (term p) U x‖ := hmul
        _ ≤ ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ((N.factorial : ℝ) * B * M * D ^ n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have hWi := hweight p i (hi'.trans hn)
          have hTi := hterm_le p hp (n - i) ((Nat.sub_le n i).trans hn)
          have hfac : (i.factorial : ℝ) ≤ (N.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (hi'.trans hn)
          have hpow : D ^ i * D ^ (n - i) = D ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hi']
          have hWT : ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U x‖ *
              ‖iteratedFDerivWithin ℝ (n - i) (term p) U x‖
                ≤ ((i.factorial : ℝ) * B * D ^ i) * (M * D ^ (n - i)) :=
            mul_le_mul hWi hTi (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0') (pow_nonneg hD0 i))
          have hkey : ((i.factorial : ℝ) * B * D ^ i) * (M * D ^ (n - i))
              ≤ (N.factorial : ℝ) * B * M * D ^ n := by
            calc ((i.factorial : ℝ) * B * D ^ i) * (M * D ^ (n - i))
                = ((i.factorial : ℝ) * B * M) * (D ^ i * D ^ (n - i)) := by ring
              _ = ((i.factorial : ℝ) * B * M) * D ^ n := by rw [hpow]
              _ ≤ ((N.factorial : ℝ) * B * M) * D ^ n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hfac hB0') hM)
                  (pow_nonneg hD0 n)
          calc (n.choose i : ℝ) *
                  ‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U x‖ *
                ‖iteratedFDerivWithin ℝ (n - i) (term p) U x‖
              = (n.choose i : ℝ) *
                  (‖iteratedFDerivWithin ℝ i (fun y => (binBump (L y - (p : ℝ)) : ℂ)) U x‖ *
                    ‖iteratedFDerivWithin ℝ (n - i) (term p) U x‖) := by ring
            _ ≤ (n.choose i : ℝ) * ((N.factorial : ℝ) * B * M * D ^ n) :=
                mul_le_mul_of_nonneg_left (hWT.trans hkey) (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
          rw [← Finset.sum_mul]
          have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hchoose]
          ring
    have hcard : S.card = 4 := by
      have hsub : (p₀ + 2) + 1 - (p₀ - 1) = (4 : ℤ) := by ring
      change (Finset.Icc (p₀ - 1) (p₀ + 2)).card = 4
      rw [Int.card_Icc, hsub]
      rfl
    have hsum_bound (n : ℕ) (hn : n ≤ N) :
        ‖iteratedFDeriv ℝ n (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) x‖
          ≤ 4 * (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
      rw [iteratedFDeriv_fun_sum_apply fun p hp =>
        ((hprod_cd p hp).contDiffAt (hU.mem_nhds hx)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ p ∈ S, ‖iteratedFDeriv ℝ n (fun y => (binBump (L y - (p : ℝ)) : ℂ) * term p y) x‖
            ≤ ∑ _p ∈ S, (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← iteratedFDerivWithin_of_isOpen n hU hx]
          exact hprod p hp n hn
        _ = 4 * (2 : ℝ) ^ n * (N.factorial : ℝ) * B * M * D ^ n := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          ring
    have hev : (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * term p y) =ᶠ[nhds x]
        (fun y => ∑ p ∈ S, (binBump (L y - (p : ℝ)) : ℂ) * term p y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq_on
    refine ⟨hfinsum_cd, fun r hr => ?_⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev r).eq_of_nhds]
    refine (hsum_bound r hr).trans ?_
    have h2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hr
    have hK : 0 ≤ 4 * ((N.factorial : ℝ) * B * M * D ^ r) :=
      mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) hM) (pow_nonneg hD0 r))
    calc 4 * (2 : ℝ) ^ r * (N.factorial : ℝ) * B * M * D ^ r
        = (4 * ((N.factorial : ℝ) * B * M * D ^ r)) * (2 : ℝ) ^ r := by ring
      _ ≤ (4 * ((N.factorial : ℝ) * B * M * D ^ r)) * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left h2 hK
      _ = 4 * (2 : ℝ) ^ N * (N.factorial : ℝ) * B * M * D ^ r := by ring

end Hilbert16.AdditiveA
