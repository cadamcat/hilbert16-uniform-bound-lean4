import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.TaylorCentreComparison
/-! # Taylor centres along a homotopy

A factor whose Taylor centre at the height `v` vanishes makes the Taylor centre of a product as small as the
next power of the height. The Taylor centres of a function along two curves with almost the same complex
value at one height therefore almost agree.
Source: `04-calculus.tex:664–669,825–855,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

private theorem jet_eq (a : ℕ) (f : ℝ → ℂ) : realJet a f = iteratedDeriv a f :=
  iteratedDeriv_eq_iterate.symm

private theorem factor_norm_le (v : ℝ) (a : ℕ) : ‖(Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ)‖ ≤ |v| ^ a := by
  have denominator : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  exact div_le_self (pow_nonneg (abs_nonneg _) _) denominator

/-- The Taylor sum of a product is a sum of shorter Taylor sums of the second factor. -/
theorem realTaylor_mul {f R : ℝ → ℂ} {M : ℕ} {t : ℝ} (v : ℝ) (hf : ContDiffAt ℝ M f t) (hR : ContDiffAt ℝ M R t) :
    realTaylor M (fun x => f x * R x) t v = ∑ a ∈ Finset.range (M + 1),
      (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * realJet a f t *
        ∑ b ∈ Finset.range (M + 1 - a), (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t := by
  let term : ℕ → ℕ → ℂ := fun a b => (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * realJet a f t *
    ((Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t)
  have flip := Finset.sum_range_diag_flip (M + 1) term
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ flip
  unfold realTaylor
  refine Finset.sum_congr rfl fun s hs => ?_
  have low : (s : ℕ∞ω) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  rw [jet_eq, iteratedDeriv_fun_mul (hf.of_le low) (hR.of_le low), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have le : a ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  simp only [term, jet_eq]
  have split : (Complex.I * (v : ℂ)) ^ s = (Complex.I * (v : ℂ)) ^ a * (Complex.I * (v : ℂ)) ^ (s - a) := by
    rw [← pow_add, Nat.add_sub_cancel' le]
  have a0 : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have b0 : ((s - a).factorial : ℂ) ≠ 0 := by exact_mod_cast (s - a).factorial_ne_zero
  have s0 : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  have choose : (s.choose a : ℂ) * (a.factorial : ℂ) * ((s - a).factorial : ℂ) = (s.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  rw [split]
  field_simp
  rw [← choose]
  ring

/-- A factor with a small Taylor centre makes the Taylor centre of a product small.
Source: `04-calculus.tex:825–855`. -/
theorem realTaylor_mul_le {f R : ℝ → ℂ} {M : ℕ} {t v K ν δ : ℝ} (hf : ContDiffAt ℝ M f t)
    (hR : ContDiffAt ℝ M R t) (short : |v| ≤ 1) (jetsF : ∀ a ≤ M, ‖realJet a f t‖ ≤ K)
    (jetsR : ∀ b ≤ M, ‖realJet b R t‖ ≤ ν) (centre : ‖realTaylor M R t v‖ ≤ δ * ν) :
    ‖realTaylor M (fun x => f x * R x) t v‖ ≤ (M + 1 : ℝ) ^ 2 * (K * ν) * (δ + |v| ^ (M + 1)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (jetsF 0 (Nat.zero_le _))
  have hν : 0 ≤ ν := (norm_nonneg _).trans (jetsR 0 (Nat.zero_le _))
  have hδ : 0 ≤ δ * ν := (norm_nonneg _).trans centre
  have hv : 0 ≤ |v| := abs_nonneg v
  rw [realTaylor_mul v hf hR]
  have each (a : ℕ) (ha : a ∈ Finset.range (M + 1)) :
      ‖(Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * realJet a f t *
        ∑ b ∈ Finset.range (M + 1 - a), (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖ ≤
        K * (δ * ν) + K * ((M + 1 : ℝ) * (|v| ^ (M + 1) * ν)) := by
    have le : a ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have total : ∑ b ∈ Finset.range (M + 1 - a), (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t =
        realTaylor M R t v - ∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
          (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t := by
      unfold realTaylor
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le (M + 1) a), add_sub_cancel_right]
    have power : |v| ^ a ≤ 1 := pow_le_one₀ hv short
    have tail : |v| ^ a * ‖∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
        (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖ ≤ (M + 1 : ℝ) * (|v| ^ (M + 1) * ν) := by
      have parts : ‖∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
          (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖ ≤
            ∑ _b ∈ Finset.Ico (M + 1 - a) (M + 1), |v| ^ (M + 1 - a) * ν := by
        refine norm_sum_le_of_le _ fun b hb => ?_
        have hb' := Finset.mem_Ico.mp hb
        rw [norm_mul]
        exact mul_le_mul ((factor_norm_le v b).trans (pow_le_pow_of_le_one hv short hb'.1))
          (jetsR b (Nat.le_of_lt_succ hb'.2)) (norm_nonneg _) (pow_nonneg hv _)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at parts
      have count : ((M + 1 - (M + 1 - a) : ℕ) : ℝ) ≤ M + 1 := by exact_mod_cast Nat.sub_le (M + 1) _
      have joined : |v| ^ a * |v| ^ (M + 1 - a) = |v| ^ (M + 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      calc |v| ^ a * ‖∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
            (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖
          ≤ |v| ^ a * (((M + 1 - (M + 1 - a) : ℕ) : ℝ) * (|v| ^ (M + 1 - a) * ν)) :=
            mul_le_mul_of_nonneg_left parts (pow_nonneg hv _)
        _ = ((M + 1 - (M + 1 - a) : ℕ) : ℝ) * (|v| ^ a * |v| ^ (M + 1 - a) * ν) := by ring
        _ ≤ (M + 1 : ℝ) * (|v| ^ (M + 1) * ν) := by
            rw [joined]
            exact mul_le_mul_of_nonneg_right count (by positivity)
    rw [norm_mul, norm_mul]
    have first : ‖(Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ)‖ * ‖realJet a f t‖ ≤ |v| ^ a * K :=
      mul_le_mul (factor_norm_le v a) (jetsF a le) (norm_nonneg _) (pow_nonneg hv _)
    refine (mul_le_mul_of_nonneg_right first (norm_nonneg _)).trans ?_
    rw [total]
    have split := norm_sub_le (realTaylor M R t v) (∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
      (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t)
    calc |v| ^ a * K * ‖realTaylor M R t v - ∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
          (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖
        ≤ |v| ^ a * K * (‖realTaylor M R t v‖ + ‖∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
          (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖) :=
          mul_le_mul_of_nonneg_left split (by positivity)
      _ = K * (|v| ^ a * ‖realTaylor M R t v‖) + K * (|v| ^ a * ‖∑ b ∈ Finset.Ico (M + 1 - a) (M + 1),
          (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b R t‖) := by ring
      _ ≤ K * (δ * ν) + K * ((M + 1 : ℝ) * (|v| ^ (M + 1) * ν)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK) (mul_le_mul_of_nonneg_left tail hK)
          calc |v| ^ a * ‖realTaylor M R t v‖ ≤ 1 * (δ * ν) :=
                mul_le_mul power centre (norm_nonneg _) zero_le_one
            _ = δ * ν := one_mul _
  refine (norm_sum_le_of_le _ each).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have base : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have extra : 0 ≤ K * (δ * ν) := mul_nonneg hK hδ
  nlinarith [mul_nonneg (mul_nonneg base (by linarith : (0 : ℝ) ≤ M + 1)) extra]

/-- Two curves of functions joined by a homotopy whose velocity is a sum of products with factors of small
Taylor centre have almost the same Taylor centre. Source: `04-calculus.tex:825–855,927–939`. -/
theorem realTaylor_homotopy_sum_le {ι : Type} [Fintype ι] {h : ℝ × ℝ → ℂ} {f : ι → ℝ → ℝ → ℂ} {R : ι → ℝ → ℂ}
    {M : ℕ} {v K δ : ℝ} {ν : ι → ℝ} {bound : ι → ℝ}
    (smooth : ∀ l ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ h (l, 0))
    (velocity : ∀ l ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s => h (s, t)) l = ∑ i, f i l t * R i t)
    (hf : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ M (f i l) 0) (hR : ∀ i, ContDiffAt ℝ M (R i) 0)
    (short : |v| ≤ 1) (nonneg : 0 ≤ δ) (jetsF : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, ∀ a ≤ M, ‖realJet a (f i l) 0‖ ≤ bound i)
    (jetsR : ∀ i, ∀ b ≤ M, ‖realJet b (R i) 0‖ ≤ ν i) (centre : ∀ i, ‖realTaylor M (R i) 0 v‖ ≤ δ * ν i)
    (product : ∀ i, bound i * ν i ≤ K) :
    ‖realTaylor M (fun t => h (1, t)) 0 v - realTaylor M (fun t => h (0, t)) 0 v‖ ≤
      Fintype.card ι * ((M + 1 : ℝ) ^ 2 * K * (δ + |v| ^ (M + 1))) := by
  have derivative (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => realTaylor M (fun t => h (s, t)) 0 v)
        (∑ i, realTaylor M (fun t => f i l t * R i t) 0 v) l := by
    have sum : HasDerivAt (fun s => ∑ a ∈ Finset.range (M + 1),
        (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * iteratedDeriv a (fun t => h (s, t)) 0)
        (∑ a ∈ Finset.range (M + 1), (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) *
          iteratedDeriv a (fun t => deriv (fun s => h (s, t)) l) 0) l :=
      HasDerivAt.fun_sum fun a _ => (hasDerivAt_parameter_jet a (smooth l hl)).const_mul _
    convert sum using 1
    · funext s
      simp only [realTaylor, jet_eq]
    · simp only [realTaylor, jet_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have low : (a : ℕ∞ω) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      rw [Filter.EventuallyEq.iteratedDeriv_eq a (velocity l hl),
        iteratedDeriv_fun_sum fun i _ => ((hf i l hl).mul (hR i)).of_le low, Finset.mul_sum]
  have bound := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := Fintype.card ι * ((M + 1 : ℝ) ^ 2 * K * (δ + |v| ^ (M + 1))))
    (fun l hl => (derivative l hl).hasDerivWithinAt)
    (fun l hl => by
      have each (i : ι) : ‖realTaylor M (fun t => f i l t * R i t) 0 v‖ ≤
          (M + 1 : ℝ) ^ 2 * K * (δ + |v| ^ (M + 1)) := by
        refine (realTaylor_mul_le (hf i l hl) (hR i) short (jetsF i l hl) (jetsR i) (centre i)).trans ?_
        have := product i
        gcongr
      refine (norm_sum_le_of_le _ fun i _ => each i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using bound

/-- The jets of a curve run at another speed. -/
theorem realJet_rescale (f : ℝ → ℂ) (c : ℝ) (a : ℕ) :
    realJet a (fun t => f (c * t)) = fun t => (c : ℂ) ^ a * realJet a f (c * t) := by
  rw [jet_eq, jet_eq]
  induction a with
  | zero => simp
  | succ a ih =>
    funext t
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have h : (fun t : ℝ => (c : ℂ) ^ a * iteratedDeriv a f (c * t)) =
        fun t : ℝ => (c ^ a : ℝ) • (fun t : ℝ => iteratedDeriv a f (c * t)) t := by
      funext t
      rw [Complex.real_smul]
      push_cast
      rfl
    rw [h]
    change deriv (fun t : ℝ => (c ^ a : ℝ) • (fun t : ℝ => iteratedDeriv a f (c * t)) t) t = _
    rw [deriv_fun_const_smul_field, deriv_comp_mul_left, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- The Taylor centre along a curve run at another speed. -/
theorem realTaylor_rescale (f : ℝ → ℂ) (M : ℕ) (c v : ℝ) :
    realTaylor M (fun t => f (c * t)) 0 v = realTaylor M f 0 (c * v) := by
  unfold realTaylor
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [realJet_rescale]
  simp only [mul_zero]
  push_cast
  ring

#print axioms realTaylor_mul
#print axioms realTaylor_mul_le
#print axioms realTaylor_homotopy_sum_le
#print axioms realJet_rescale
#print axioms realTaylor_rescale

end Hilbert16.CleanRoom
