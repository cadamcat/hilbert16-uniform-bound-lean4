import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalSolution
/-!
# Submultiplicative Lax weights and side-degree bounds for layer majorants

The 1D weight `laxWeight n = 1 / (16 * (n + 1)^2)` is submultiplicative under
Cauchy convolution on `Finset.antidiagonal`. Its product over a multi-index is
therefore submultiplicative under multivariable polynomial multiplication. We
also record the superadditivity of the minimum of the left and right fast
degrees `k(μ) = min(|m|, |n|)` and the quadratic exponent inequality that
absorbs the Cauchy state-derivative factor in the balanced drift product.
Source: `07-regular.tex:237–288`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Finset Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-! ### 1D Lax submultiplicative weight -/

/-- The 1D Lax weight `1 / (16 * (n + 1)^2)`. -/
def laxWeight (n : ℕ) : ℝ :=
  1 / (16 * ((n : ℝ) + 1) ^ 2)

theorem laxWeight_pos (n : ℕ) : 0 < laxWeight n := by
  unfold laxWeight
  positivity

theorem laxWeight_nonneg (n : ℕ) : 0 ≤ laxWeight n :=
  (laxWeight_pos n).le

theorem laxWeight_zero : laxWeight 0 = 1 / 16 := by
   unfold laxWeight
   ring

theorem laxWeight_le_one (n : ℕ) : laxWeight n ≤ 1 := by
  unfold laxWeight
  have h1 : (1 : ℝ) ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact div_le_one_of_le₀ h1 (by positivity)

theorem laxWeight_pred_le {j : ℕ} (hj : j ≠ 0) :
    laxWeight (j - 1) ≤ 4 * laxWeight j := by
  unfold laxWeight
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
    have : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
    exact_mod_cast this
  rw [hcast, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem laxWeight_sub_le {a b : ℕ} (h : b ≤ a) :
    laxWeight (a - b) ≤ (4 : ℝ) ^ b * laxWeight a := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have ha : a - b ≠ 0 := by omega
    have h1 : a - (b + 1) = (a - b) - 1 := by omega
    rw [h1, pow_succ', mul_assoc]
    exact (laxWeight_pred_le ha).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ a ∈ range N, (1 : ℝ) / ((a : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases N with _ | m
  · simp
  · suffices h : ∀ m : ℕ,
        ∑ a ∈ range (m + 1), (1 : ℝ) / ((a : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) by
      have hm := h m
      have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      have hstep : 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div (1 : ℝ) (1 : ℝ) (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

theorem sum_antidiagonal_laxWeight (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, laxWeight p.1 * laxWeight p.2 ≤ laxWeight n := by
  have hpoint : ∀ p ∈ Finset.antidiagonal n,
      laxWeight p.1 * laxWeight p.2 ≤
        (1 / 4 : ℝ) * laxWeight n *
          (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hsum : ((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1) = (n : ℝ) + 2 := by
      have : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hp
      linarith
    unfold laxWeight
    rcases le_total ((n : ℝ) + 1) (2 * ((p.1 : ℝ) + 1)) with h1 | h1
    · have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * ((p.1 : ℝ) + 1) ^ 2 := by nlinarith
      have hle : 1 / (16 * ((p.1 : ℝ) + 1) ^ 2) ≤ 4 / (16 * ((n : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hpos2 : (0 : ℝ) ≤ 1 / ((p.1 : ℝ) + 1) ^ 2 := by positivity
      calc (1 / (16 * ((p.1 : ℝ) + 1) ^ 2)) * (1 / (16 * ((p.2 : ℝ) + 1) ^ 2))
          ≤ (4 / (16 * ((n : ℝ) + 1) ^ 2)) * (1 / (16 * ((p.2 : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (1 / 4) * (1 / (16 * ((n : ℝ) + 1) ^ 2)) * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
            field_simp; ring
        _ ≤ (1 / 4) * (1 / (16 * ((n : ℝ) + 1) ^ 2)) *
              (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) := by
            gcongr
            linarith
    · have h2 : (n : ℝ) + 1 ≤ 2 * ((p.2 : ℝ) + 1) := by linarith
      have hle : 1 / (16 * ((p.2 : ℝ) + 1) ^ 2) ≤ 4 / (16 * ((n : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hpos2 : (0 : ℝ) ≤ 1 / ((p.2 : ℝ) + 1) ^ 2 := by positivity
      calc (1 / (16 * ((p.1 : ℝ) + 1) ^ 2)) * (1 / (16 * ((p.2 : ℝ) + 1) ^ 2))
          ≤ (1 / (16 * ((p.1 : ℝ) + 1) ^ 2)) * (4 / (16 * ((n : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (1 / 4) * (1 / (16 * ((n : ℝ) + 1) ^ 2)) * (1 / ((p.1 : ℝ) + 1) ^ 2) := by
            field_simp; ring
        _ ≤ (1 / 4) * (1 / (16 * ((n : ℝ) + 1) ^ 2)) *
              (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) := by
            gcongr
            linarith
  calc ∑ p ∈ Finset.antidiagonal n, laxWeight p.1 * laxWeight p.2
      ≤ ∑ p ∈ Finset.antidiagonal n,
          (1 / 4 : ℝ) * laxWeight n *
            (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = (1 / 4 : ℝ) * laxWeight n *
          ((∑ p ∈ Finset.antidiagonal n, 1 / ((p.1 : ℝ) + 1) ^ 2) +
           (∑ p ∈ Finset.antidiagonal n, 1 / ((p.2 : ℝ) + 1) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (1 / 4 : ℝ) * laxWeight n *
          ((∑ a ∈ range (n + 1), 1 / ((a : ℝ) + 1) ^ 2) +
           (∑ a ∈ range (n + 1), 1 / ((a : ℝ) + 1) ^ 2)) := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => 1 / ((a : ℝ) + 1) ^ 2)]
        have hswap : (∑ p ∈ Finset.antidiagonal n, 1 / ((p.2 : ℝ) + 1) ^ 2) =
            ∑ p ∈ Finset.antidiagonal n, 1 / ((p.1 : ℝ) + 1) ^ 2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_antidiagonal] at hp ⊢
            omega
          · intro p₁ _ p₂ _ h
            ext
            · exact congrArg Prod.snd h
            · exact congrArg Prod.fst h
          · intro p hp
            refine ⟨(p.2, p.1), ?_, ?_⟩
            · rw [Finset.mem_antidiagonal] at hp ⊢
              omega
            · ext <;> rfl
          · intro p _
            rfl
        rw [hswap, Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => 1 / ((a : ℝ) + 1) ^ 2)]
    _ ≤ (1 / 4 : ℝ) * laxWeight n * (2 + 2) := by
        have hpos : 0 ≤ (1 / 4 : ℝ) * laxWeight n :=
          mul_nonneg (by norm_num) (laxWeight_nonneg n)
        have h2 := sum_inv_sq_le_two (n + 1)
        exact mul_le_mul_of_nonneg_left (add_le_add h2 h2) hpos
    _ = laxWeight n := by ring

/-! ### Multi-index Lax weight -/

/-- Product of `laxWeight` over all coordinates of a finitely supported multi-index. -/
def laxFinsuppWeight {m : ℕ} (a : Fin m →₀ ℕ) : ℝ :=
  ∏ i : Fin m, laxWeight (a i)

theorem laxFinsuppWeight_pos {m : ℕ} (a : Fin m →₀ ℕ) : 0 < laxFinsuppWeight a :=
  Finset.prod_pos fun i _ => laxWeight_pos (a i)

theorem laxFinsuppWeight_nonneg {m : ℕ} (a : Fin m →₀ ℕ) : 0 ≤ laxFinsuppWeight a :=
  (laxFinsuppWeight_pos a).le

theorem laxFinsuppWeight_le_one {m : ℕ} (a : Fin m →₀ ℕ) : laxFinsuppWeight a ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => laxWeight_nonneg (a i)) (fun i _ => laxWeight_le_one (a i))

theorem laxFinsuppWeight_zero (m : ℕ) :
    laxFinsuppWeight (0 : Fin m →₀ ℕ) = (1 / 16 : ℝ) ^ m := by
  simp [laxFinsuppWeight, laxWeight_zero]

theorem mul_laxFinsuppWeight_zero (m : ℕ) :
    (16 : ℝ) ^ m * laxFinsuppWeight (0 : Fin m →₀ ℕ) = 1 := by
  rw [laxFinsuppWeight_zero, ← mul_pow]
  norm_num

theorem laxFinsuppWeight_sub_le {m : ℕ} {a b : Fin m →₀ ℕ} (h : b ≤ a) :
    laxFinsuppWeight (a - b) ≤ (4 : ℝ) ^ (∑ i : Fin m, b i) * laxFinsuppWeight a := by
  unfold laxFinsuppWeight
  calc ∏ i : Fin m, laxWeight ((a - b) i)
      ≤ ∏ i : Fin m, ((4 : ℝ) ^ (b i) * laxWeight (a i)) := by
        refine Finset.prod_le_prod₀ (fun i _ => laxWeight_nonneg _) (fun i _ => ?_)
        simpa [Finsupp.tsub_apply] using laxWeight_sub_le (h i)
    _ = (∏ i : Fin m, (4 : ℝ) ^ (b i)) * ∏ i : Fin m, laxWeight (a i) :=
        Finset.prod_mul_distrib
    _ = (4 : ℝ) ^ (∑ i : Fin m, b i) * ∏ i : Fin m, laxWeight (a i) := by
        rw [Finset.prod_pow_eq_pow_sum]

theorem sum_antidiagonal_laxFinsuppWeight {m : ℕ} (a : Fin m →₀ ℕ) :
    ∑ p ∈ Finset.antidiagonal a, laxFinsuppWeight p.1 * laxFinsuppWeight p.2 ≤
      laxFinsuppWeight a := by
  have hbij :
      (∑ p ∈ Finset.antidiagonal a, laxFinsuppWeight p.1 * laxFinsuppWeight p.2) =
        ∑ f ∈ Fintype.piFinset (fun i : Fin m => Finset.antidiagonal (a i)),
          ∏ i : Fin m, (laxWeight (f i).1 * laxWeight (f i).2) := by
    refine Finset.sum_bij (fun p _ i => (p.1 i, p.2 i)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_antidiagonal] at hp ⊢
      exact DFunLike.congr_fun hp i
    · intro p₁ _ p₂ _ h
      ext i
      · exact congrArg Prod.fst (congrFun h i)
      · exact congrArg Prod.snd (congrFun h i)
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨(Finsupp.equivFunOnFinite.symm (fun i => (f i).1),
               Finsupp.equivFunOnFinite.symm (fun i => (f i).2)), ?_, ?_⟩
      · rw [Finset.mem_antidiagonal]
        ext i
        change (f i).1 + (f i).2 = a i
        exact Finset.mem_antidiagonal.mp (hf i)
      · ext i <;> rfl
    · intro p _
      unfold laxFinsuppWeight
      rw [← Finset.prod_mul_distrib]
  have hprod := (Finset.prod_univ_sum
    (t := fun i : Fin m => Finset.antidiagonal (a i))
    (f := fun (_ : Fin m) (q : ℕ × ℕ) => laxWeight q.1 * laxWeight q.2)).symm
  rw [hbij, hprod]
  unfold laxFinsuppWeight
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => sum_antidiagonal_laxWeight (a i))
  exact Finset.sum_nonneg fun p _ => mul_nonneg (laxWeight_nonneg p.1) (laxWeight_nonneg p.2)

/-! ### Left, right, and minimum side degrees -/

/-- Total left fast degree `|m|` of a joint layer multi-index `μ = (m, n)`. -/
def layerLeftDegree (S : LayerSpec) (μ : LayerFastIndex S) : ℕ :=
  ∑ i : Fin S.left.count, μ (Fin.castAdd S.right.count i)

/-- Total right fast degree `|n|` of a joint layer multi-index `μ = (m, n)`. -/
def layerRightDegree (S : LayerSpec) (μ : LayerFastIndex S) : ℕ :=
  ∑ i : Fin S.right.count, μ (Fin.natAdd S.left.count i)

/-- Minimum side degree `k(μ) = min(|m|, |n|)`. -/
def layerMinSideDegree (S : LayerSpec) (μ : LayerFastIndex S) : ℕ :=
  min (layerLeftDegree S μ) (layerRightDegree S μ)

@[simp]
theorem layerLeftDegree_zero (S : LayerSpec) : layerLeftDegree S 0 = 0 :=
  Finset.sum_const_zero

@[simp]
theorem layerRightDegree_zero (S : LayerSpec) : layerRightDegree S 0 = 0 :=
  Finset.sum_const_zero

@[simp]
theorem layerMinSideDegree_zero (S : LayerSpec) : layerMinSideDegree S 0 = 0 := by
  simp [layerMinSideDegree]

theorem layerLeftDegree_add (S : LayerSpec) (μ₁ μ₂ : LayerFastIndex S) :
    layerLeftDegree S (μ₁ + μ₂) = layerLeftDegree S μ₁ + layerLeftDegree S μ₂ := by
  unfold layerLeftDegree
  exact (Finset.sum_congr rfl fun i _ => rfl).trans Finset.sum_add_distrib

theorem layerRightDegree_add (S : LayerSpec) (μ₁ μ₂ : LayerFastIndex S) :
    layerRightDegree S (μ₁ + μ₂) = layerRightDegree S μ₁ + layerRightDegree S μ₂ := by
  unfold layerRightDegree
  exact (Finset.sum_congr rfl fun i _ => rfl).trans Finset.sum_add_distrib

theorem layerLeftDegree_add_layerRightDegree (S : LayerSpec) (μ : LayerFastIndex S) :
    layerLeftDegree S μ + layerRightDegree S μ = additiveFastDegree μ := by
  unfold layerLeftDegree layerRightDegree additiveFastDegree
  exact (Fin.sum_univ_add μ).symm

theorem layerMinSideDegree_le_additiveFastDegree (S : LayerSpec) (μ : LayerFastIndex S) :
    layerMinSideDegree S μ ≤ additiveFastDegree μ := by
  have h := layerLeftDegree_add_layerRightDegree S μ
  unfold layerMinSideDegree
  omega

theorem layerMinSideDegree_superadd (S : LayerSpec) (μ₁ μ₂ : LayerFastIndex S) :
    layerMinSideDegree S μ₁ + layerMinSideDegree S μ₂ ≤ layerMinSideDegree S (μ₁ + μ₂) := by
  unfold layerMinSideDegree
  rw [layerLeftDegree_add, layerRightDegree_add]
  omega

theorem layerLeftDegree_pos_of_leftCharge_ne_zero (S : LayerSpec) (μ : LayerFastIndex S)
    (h : layerLeftCharge S μ ≠ 0) : 1 ≤ layerLeftDegree S μ := by
  by_contra h0
  have hzero : layerLeftDegree S μ = 0 := by omega
  unfold layerLeftDegree at hzero
  rw [Finset.sum_eq_zero_iff] at hzero
  apply h
  unfold layerLeftCharge
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hzero i hi, mul_zero]

theorem layerRightDegree_pos_of_rightCharge_ne_zero (S : LayerSpec) (μ : LayerFastIndex S)
    (h : layerRightCharge S μ ≠ 0) : 1 ≤ layerRightDegree S μ := by
  by_contra h0
  have hzero : layerRightDegree S μ = 0 := by omega
  unfold layerRightDegree at hzero
  rw [Finset.sum_eq_zero_iff] at hzero
  apply h
  unfold layerRightCharge
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hzero i hi, mul_zero]

theorem layerMinSideDegree_pos_of_balanced (S : LayerSpec) (μ : LayerFastIndex S)
    (hbal : layerImbalance S μ = 0) (hleft : layerLeftCharge S μ ≠ 0) :
    1 ≤ layerMinSideDegree S μ := by
  have hright : layerRightCharge S μ ≠ 0 := by
    unfold layerImbalance at hbal
    omega
  have h1 := layerLeftDegree_pos_of_leftCharge_ne_zero S μ hleft
  have h2 := layerRightDegree_pos_of_rightCharge_ne_zero S μ hright
  unfold layerMinSideDegree
  omega

theorem drift_exp_absorb {k₁ k₂ k : ℕ} (hk₂ : 1 ≤ k₂) (hsum : k₁ + k₂ ≤ k) :
    k₁ + k₁ ^ 2 + k₂ ^ 2 ≤ k ^ 2 := by
  nlinarith

theorem drift_pow_two_absorb {k₁ k₂ k : ℕ} (hk₂ : 1 ≤ k₂) (hsum : k₁ + k₂ ≤ k) :
    (2 : ℝ) ^ k₁ * (2 : ℝ) ^ (k₁ ^ 2) * (2 : ℝ) ^ (k₂ ^ 2) ≤ (2 : ℝ) ^ (k ^ 2) := by
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (drift_exp_absorb hk₂ hsum)

/-- Fixed-side degree `|r|` of a tail request `r`. -/
def layerRequestFixedDegree {S : LayerSpec} : LayerTailRequest S → ℕ
  | .left m => additiveFastDegree m
  | .right n => additiveFastDegree n

theorem layerLeftDegree_append (S : LayerSpec)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerLeftDegree S (Fin.append m n) = additiveFastDegree m := by
  unfold layerLeftDegree additiveFastDegree
  simp [Fin.append_left]

theorem layerRightDegree_append (S : LayerSpec)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerRightDegree S (Fin.append m n) = additiveFastDegree n := by
  unfold layerRightDegree additiveFastDegree
  simp [Fin.append_right]

theorem layerMinSideDegree_request_le (S : LayerSpec) (r : LayerTailRequest S) :
    ∀ ν : Fin r.dimension → ℕ,
      layerMinSideDegree S (r.index ν) ≤ layerRequestFixedDegree r := by
  cases r with
  | left m =>
    dsimp [LayerTailRequest.dimension, LayerTailRequest.index, layerRequestFixedDegree]
    intro ν
    unfold layerMinSideDegree
    rw [layerLeftDegree_append, layerRightDegree_append]
    exact min_le_left _ _
  | right n =>
    dsimp [LayerTailRequest.dimension, LayerTailRequest.index, layerRequestFixedDegree]
    intro ν
    unfold layerMinSideDegree
    rw [layerLeftDegree_append, layerRightDegree_append]
    exact min_le_right _ _

theorem additiveFastDegree_append {a b : ℕ} (m : Fin a → ℕ) (n : Fin b → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem additiveFastDegree_request (S : LayerSpec) (r : LayerTailRequest S) :
    ∀ ν : Fin r.dimension → ℕ,
      additiveFastDegree (r.index ν) = layerRequestFixedDegree r + additiveFastDegree ν := by
  cases r with
  | left m =>
    intro ν
    exact additiveFastDegree_append m ν
  | right n =>
    intro ν
    exact (additiveFastDegree_append ν n).trans (add_comm _ _)

theorem int_cast_norm_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
  rw [Complex.norm_intCast]
  have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  exact_mod_cast this

/-! ### Geometric series, factorial, and power bounds -/

theorem sum_fin_pow_half_le (d : ℕ) :
    ∑ l : Fin d, (1 / 2 : ℝ) ^ (l : ℕ) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (1 / 2 : ℝ) ^ l)]
  rw [geom_sum_eq (by norm_num)]
  have h1 : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ d := by ring
  rw [h1]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
  linarith

theorem summable_fastDegree_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ν : Fin k → ℕ => r ^ additiveFastDegree ν) := by
  unfold additiveFastDegree
  induction k with
  | zero =>
      apply summable_of_hasFiniteSupport
      have hsub : Function.support (fun ν : Fin 0 → ℕ => r ^ (∑ i, ν i)) ⊆
          {fun _ => (0 : ℕ)} := by
        intro ν _
        exact funext fun i => Fin.elim0 i
      exact (Set.finite_singleton _).subset hsub
  | succ k ih =>
      have hgeom : Summable (fun n : ℕ => r ^ n) :=
        summable_geometric_of_lt_one hr0 hr1
      have hnorm1 : Summable (fun n : ℕ => ‖r ^ n‖) := by
        have heq : (fun n : ℕ => ‖r ^ n‖) = (fun n : ℕ => r ^ n) := by
          funext n
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hgeom
      have hnorm2 : Summable (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖) := by
        have heq : (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖)
            = (fun u : Fin k → ℕ => r ^ (∑ i, u i)) := by
          funext u
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact ih
      have hF : Summable (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
          (g := fun u : Fin k → ℕ => r ^ (∑ i, u i)) hnorm1 hnorm2
      let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ℕ)
      have heq : (fun ν : Fin (k + 1) → ℕ => r ^ (∑ i, ν i))
          = (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) ∘ e.symm := by
        funext ν
        simp only [Function.comp_apply]
        have h1 : e.symm ν = (ν (Fin.last k), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show r ^ (∑ i, ν i) = r ^ (ν (Fin.last k)) * r ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      rw [heq]
      obtain ⟨A, hA⟩ := hF
      exact ((Equiv.hasSum_iff e.symm).mpr hA).summable

theorem tsum_fastDegree_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' ν : Fin k → ℕ, r ^ additiveFastDegree ν) = (1 - r)⁻¹ ^ k := by
  unfold additiveFastDegree
  induction k with
  | zero =>
      rw [tsum_fintype, Fintype.sum_unique, pow_zero]
      simp
  | succ k ih =>
      have hgeom : Summable (fun n : ℕ => r ^ n) :=
        summable_geometric_of_lt_one hr0 hr1
      have hnorm1 : Summable (fun n : ℕ => ‖r ^ n‖) := by
        have heq : (fun n : ℕ => ‖r ^ n‖) = (fun n : ℕ => r ^ n) := by
          funext n
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hgeom
      have hIH : Summable (fun u : Fin k → ℕ => r ^ (∑ i, u i)) :=
        summable_fastDegree_geometric k hr0 hr1
      have hnorm2 : Summable (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖) := by
        have heq : (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖)
            = (fun u : Fin k → ℕ => r ^ (∑ i, u i)) := by
          funext u
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hIH
      have hF : Summable
          (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
          (g := fun u : Fin k → ℕ => r ^ (∑ i, u i)) hnorm1 hnorm2
      have hprod := hgeom.tsum_mul_tsum hIH hF
      rw [tsum_geometric_of_lt_one hr0 hr1, ih] at hprod
      let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ℕ)
      have hpoint : ∀ ν : Fin (k + 1) → ℕ,
          (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) (e.symm ν)
            = r ^ (∑ i, ν i) := by
        intro ν
        have h1 : e.symm ν
            = (ν (Fin.last k), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show r ^ (ν (Fin.last k)) * r ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
          = r ^ (∑ i, ν i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      have hReindex : HasSum (fun ν : Fin (k + 1) → ℕ => r ^ (∑ i, ν i))
          ((1 - r)⁻¹ * (1 - r)⁻¹ ^ k) := by
        have h2 := (Equiv.hasSum_iff e.symm).mpr hF.hasSum
        rw [← hprod] at h2
        simpa only [Function.comp_def, hpoint] using h2
      exact hReindex.tsum_eq.trans (by rw [pow_succ]; ring)

theorem factorial_sum_le_pow_mul_prod_factorial {d : ℕ} (ν : Fin d → ℕ) :
    ((∑ i : Fin d, ν i).factorial : ℝ) ≤
      ((2 : ℝ) ^ d) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hchoose : (ν 0 + ∑ i : Fin d, ν i.succ).factorial ≤
        2 ^ (ν 0 + ∑ i : Fin d, ν i.succ) *
          ((ν 0).factorial * (∑ i : Fin d, ν i.succ).factorial) := by
      have hc2 : (ν 0 + ∑ i : Fin d, ν i.succ).choose (ν 0) ≤ 2 ^ (ν 0 + ∑ i : Fin d, ν i.succ) :=
        Nat.choose_le_two_pow (ν 0 + ∑ i : Fin d, ν i.succ) (ν 0)
      have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (ν 0) (∑ i : Fin d, ν i.succ))
      rw [Nat.add_sub_cancel_left] at hmul
      rw [← hmul, mul_assoc]
      exact Nat.mul_le_mul_right _ hc2
    have hchoose_r : ((ν 0 + ∑ i : Fin d, ν i.succ).factorial : ℝ) ≤
        (2 : ℝ) ^ (ν 0 + ∑ i : Fin d, ν i.succ) *
          (((ν 0).factorial : ℝ) * ((∑ i : Fin d, ν i.succ).factorial : ℝ)) := by
      exact_mod_cast hchoose
    have hih := ih (fun i => ν i.succ)
    have hstep1 : ((ν 0 + ∑ i : Fin d, ν i.succ).factorial : ℝ) ≤
        (2 : ℝ) ^ (ν 0 + ∑ i : Fin d, ν i.succ) *
          (((ν 0).factorial : ℝ) *
            (((2 : ℝ) ^ d) ^ (∑ i : Fin d, ν i.succ) * ∏ i : Fin d, ((ν i.succ).factorial : ℝ))) :=
      hchoose_r.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)) (by positivity))
    have hstep2 : ((2 : ℝ) ^ d) ^ (∑ i : Fin d, ν i.succ) ≤
        ((2 : ℝ) ^ d) ^ (ν 0 + ∑ i : Fin d, ν i.succ) :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_add_left _ _)
    calc ((ν 0 + ∑ i : Fin d, ν i.succ).factorial : ℝ)
        ≤ (2 : ℝ) ^ (ν 0 + ∑ i : Fin d, ν i.succ) *
            (((ν 0).factorial : ℝ) *
              (((2 : ℝ) ^ d) ^ (∑ i : Fin d, ν i.succ) * ∏ i : Fin d, ((ν i.succ).factorial : ℝ))) := hstep1
      _ ≤ (2 : ℝ) ^ (ν 0 + ∑ i : Fin d, ν i.succ) *
            (((ν 0).factorial : ℝ) *
              (((2 : ℝ) ^ d) ^ (ν 0 + ∑ i : Fin d, ν i.succ) * ∏ i : Fin d, ((ν i.succ).factorial : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by positivity)
          exact mul_le_mul_of_nonneg_right hstep2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = ((2 : ℝ) ^ (d + 1)) ^ (ν 0 + ∑ i : Fin d, ν i.succ) *
            (((ν 0).factorial : ℝ) * ∏ i : Fin d, ((ν i.succ).factorial : ℝ)) := by
          rw [pow_succ', mul_pow]
          ring

theorem pow_self_le_exp_pow_mul_prod_factorial {d : ℕ} (ν : Fin d → ℕ) :
    ((∑ i : Fin d, ν i : ℕ) : ℝ) ^ (∑ i : Fin d, ν i) ≤
      (Real.exp 1 * (2 : ℝ) ^ d) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
  let N := ∑ i : Fin d, ν i
  have h1 := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at h1
  have hexp : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
    have : (N : ℝ) = (N : ℝ) * 1 := by ring
    rw [this, Real.exp_nat_mul]
  rw [hexp] at h1
  have h2 := factorial_sum_le_pow_mul_prod_factorial ν
  calc (N : ℝ) ^ N
      ≤ Real.exp 1 ^ N * (N.factorial : ℝ) := h1
    _ ≤ Real.exp 1 ^ N * (((2 : ℝ) ^ d) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (2 : ℝ) ^ d) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
        rw [mul_pow, mul_assoc]

theorem succ_pow_le_exp_mul_factorial (j : ℕ) :
    ((j : ℝ) + 1) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp ((j : ℝ) + 1) (by positivity) j
  rw [div_le_iff₀ (by positivity)] at h
  have hexp : Real.exp ((j : ℝ) + 1) = Real.exp 1 ^ (j + 1) := by
    have : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [this, Real.exp_nat_mul]
  rw [← hexp]
  exact h

end Hilbert16.OneRateLayers

