import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerDriftProduct
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.FormalSolution
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.LayerFieldTaylorBound
import Hilbert16.OneRateLayers.Pending.LayerMajorantWeights
import Hilbert16.OneRateLayers.Pending.LayerSliceCauchy
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
/-!
# Majorant convolution bounds for `layerComposition` and `layerDriftProduct`

We combine the multi-index Lax weight `laxFinsuppWeight`, the quadratic
side-degree weight `2 ^ (k(μ)^2)`, the slow-order weight `(C₁ * (J + 1)) ^ j`,
and the fast-degree weight `A ^ |μ|` into a single submultiplicative weight
`layerFinsuppMajorant S C₁ A J a`. This yields inductive bounds for polynomial
powers `(T ^ l).coeff a`, the formal substitution `layerComposition`, and the
balanced drift product `layerDriftProduct`.
Source: `07-regular.tex:251–288`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Finset MvPolynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : LayerSpec}

/-! ### Coordinate projections on `Fin (layerFastDimension S + 1) →₀ ℕ` -/

/-- The fast multi-index part of a formal multi-index `a : Fin (layerFastDimension S + 1) →₀ ℕ`. -/
def layerFinsuppFast (a : Fin (layerFastDimension S + 1) →₀ ℕ) : LayerFastIndex S :=
  fun i => a (Fin.castSucc i)

/-- The slow-order coordinate of a formal multi-index `a : Fin (layerFastDimension S + 1) →₀ ℕ`. -/
def layerFinsuppSlow (a : Fin (layerFastDimension S + 1) →₀ ℕ) : ℕ :=
  a (Fin.last (layerFastDimension S))

/-- Total fast degree of `a`. -/
def layerFinsuppFastDegree (a : Fin (layerFastDimension S + 1) →₀ ℕ) : ℕ :=
  additiveFastDegree (layerFinsuppFast a)

/-- Minimum side degree `k` of the fast part of `a`. -/
def layerFinsuppMinSide (a : Fin (layerFastDimension S + 1) →₀ ℕ) : ℕ :=
  layerMinSideDegree (S := S) (layerFinsuppFast a)

@[simp]
theorem layerFinsuppFast_zero :
    layerFinsuppFast (S := S) 0 = 0 := rfl

@[simp]
theorem layerFinsuppSlow_zero :
    layerFinsuppSlow (S := S) 0 = 0 := rfl

@[simp]
theorem layerFinsuppFastDegree_zero :
    layerFinsuppFastDegree (S := S) 0 = 0 := by
  simp [layerFinsuppFastDegree, additiveFastDegree]

@[simp]
theorem layerFinsuppMinSide_zero :
    layerFinsuppMinSide (S := S) 0 = 0 := by
  simp [layerFinsuppMinSide]

theorem layerFinsuppFast_add (a b : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppFast (a + b) = layerFinsuppFast a + layerFinsuppFast b := rfl

theorem layerFinsuppSlow_add (a b : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppSlow (a + b) = layerFinsuppSlow a + layerFinsuppSlow b := rfl

theorem layerFinsuppFastDegree_add (a b : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppFastDegree (a + b) = layerFinsuppFastDegree a + layerFinsuppFastDegree b := by
  unfold layerFinsuppFastDegree additiveFastDegree layerFinsuppFast
  exact (Finset.sum_congr rfl fun i _ => rfl).trans Finset.sum_add_distrib

theorem layerFinsuppMinSide_superadd (a b : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppMinSide a + layerFinsuppMinSide b ≤ layerFinsuppMinSide (a + b) :=
  layerMinSideDegree_superadd S (layerFinsuppFast a) (layerFinsuppFast b)

theorem layerFinsuppSlow_mono {a b : Fin (layerFastDimension S + 1) →₀ ℕ} (h : a ≤ b) :
    layerFinsuppSlow a ≤ layerFinsuppSlow b :=
  h (Fin.last (layerFastDimension S))

theorem layerFinsuppFastDegree_mono {a b : Fin (layerFastDimension S + 1) →₀ ℕ} (h : a ≤ b) :
    layerFinsuppFastDegree a ≤ layerFinsuppFastDegree b := by
  unfold layerFinsuppFastDegree additiveFastDegree layerFinsuppFast
  exact Finset.sum_le_sum fun i _ => h (Fin.castSucc i)

theorem layerFinsuppMinSide_mono {a b : Fin (layerFastDimension S + 1) →₀ ℕ} (h : a ≤ b) :
    layerFinsuppMinSide a ≤ layerFinsuppMinSide b := by
  unfold layerFinsuppMinSide layerMinSideDegree
  have hL : layerLeftDegree S (layerFinsuppFast a) ≤ layerLeftDegree S (layerFinsuppFast b) :=
    Finset.sum_le_sum fun i _ => h (Fin.castSucc (Fin.castAdd S.right.count i))
  have hR : layerRightDegree S (layerFinsuppFast a) ≤ layerRightDegree S (layerFinsuppFast b) :=
    Finset.sum_le_sum fun i _ => h (Fin.castSucc (Fin.natAdd S.left.count i))
  omega

theorem sum_finsupp_eq_slow_add_fastDegree (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    (∑ i : Fin (layerFastDimension S + 1), a i) = layerFinsuppSlow a + layerFinsuppFastDegree a := by
  rw [Fin.sum_univ_castSucc, add_comm]
  rfl

@[simp]
theorem layerFinsuppFast_formalIndex (j : ℕ) (μ : LayerFastIndex S) :
    layerFinsuppFast (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) = μ := by
  funext i
  exact layerFormalIndex_castSucc j μ i

@[simp]
theorem layerFinsuppSlow_formalIndex (j : ℕ) (μ : LayerFastIndex S) :
    layerFinsuppSlow (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) = j :=
  layerFormalIndex_last_FormalSolution j μ

@[simp]
theorem layerFinsuppFastDegree_formalIndex (j : ℕ) (μ : LayerFastIndex S) :
    layerFinsuppFastDegree (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) =
      additiveFastDegree μ := by
  simp [layerFinsuppFastDegree]

@[simp]
theorem layerFinsuppMinSide_formalIndex (j : ℕ) (μ : LayerFastIndex S) :
    layerFinsuppMinSide (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) =
      layerMinSideDegree S μ := by
  simp [layerFinsuppMinSide]

theorem equivFunOnFinite_symm_layerFormalIndex (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm (layerFormalIndex S (layerFinsuppSlow a) (layerFinsuppFast a)) =
      a := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · exact layerFormalIndex_last_FormalSolution (layerFinsuppSlow a) (layerFinsuppFast a)
  · intro i
    exact layerFormalIndex_castSucc (layerFinsuppSlow a) (layerFinsuppFast a) i

/-! ### Submultiplicative inductive majorant weight -/

/-- Combined majorant weight on `Fin (layerFastDimension S + 1) →₀ ℕ`. -/
def layerFinsuppMajorant (S : LayerSpec) (C₁ A : ℝ) (J : ℕ)
    (a : Fin (layerFastDimension S + 1) →₀ ℕ) : ℝ :=
  laxFinsuppWeight a *
    (2 : ℝ) ^ ((layerFinsuppMinSide a) ^ 2) *
    (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow a) *
    A ^ (layerFinsuppFastDegree a)

/-- Combined majorant weight at slow order `j` and fast multi-index `μ`. -/
def layerMajorantWeight (S : LayerSpec) (C₁ A : ℝ) (J j : ℕ) (μ : LayerFastIndex S) : ℝ :=
  layerFinsuppMajorant S C₁ A J (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ))

theorem layerMajorantWeight_eq (S : LayerSpec) (C₁ A : ℝ) (J j : ℕ) (μ : LayerFastIndex S) :
    layerMajorantWeight S C₁ A J j μ =
      laxFinsuppWeight (Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)) *
        (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
        (C₁ * ((J : ℝ) + 1)) ^ j *
        A ^ (additiveFastDegree μ) := by
  simp [layerMajorantWeight, layerFinsuppMajorant]

theorem layerFinsuppMajorant_eq_layerMajorantWeight (S : LayerSpec) (C₁ A : ℝ) (J : ℕ)
    (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppMajorant S C₁ A J a =
      layerMajorantWeight S C₁ A J (layerFinsuppSlow a) (layerFinsuppFast a) := by
  unfold layerMajorantWeight
  rw [equivFunOnFinite_symm_layerFormalIndex]

theorem layerFinsuppMajorant_pos {C₁ A : ℝ} (hC₁ : 0 < C₁) (hA : 0 < A) (J : ℕ)
    (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    0 < layerFinsuppMajorant S C₁ A J a := by
  unfold layerFinsuppMajorant
  have hw := laxFinsuppWeight_pos a
  positivity

theorem layerFinsuppMajorant_nonneg {C₁ A : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (J : ℕ)
    (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    0 ≤ layerFinsuppMajorant S C₁ A J a := by
  unfold layerFinsuppMajorant
  have hw := laxFinsuppWeight_nonneg a
  positivity

theorem mul_layerFinsuppMajorant_zero (C₁ A : ℝ) (J : ℕ) :
    (16 : ℝ) ^ (layerFastDimension S + 1) * layerFinsuppMajorant S C₁ A J 0 = 1 := by
  unfold layerFinsuppMajorant
  simp [mul_laxFinsuppWeight_zero]

theorem sum_antidiagonal_layerFinsuppMajorant {C₁ A : ℝ}
    (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (J : ℕ)
    (a : Fin (layerFastDimension S + 1) →₀ ℕ) :
    ∑ p ∈ Finset.antidiagonal a,
      layerFinsuppMajorant S C₁ A J p.1 * layerFinsuppMajorant S C₁ A J p.2 ≤
    layerFinsuppMajorant S C₁ A J a := by
  let tailFactor : ℝ :=
    (2 : ℝ) ^ ((layerFinsuppMinSide a) ^ 2) *
      (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow a) *
      A ^ (layerFinsuppFastDegree a)
  have hpoint : ∀ p ∈ Finset.antidiagonal a,
      layerFinsuppMajorant S C₁ A J p.1 * layerFinsuppMajorant S C₁ A J p.2 ≤
        (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) * tailFactor := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hmin_le : (layerFinsuppMinSide p.1) ^ 2 + (layerFinsuppMinSide p.2) ^ 2 ≤
        (layerFinsuppMinSide a) ^ 2 := by
      have hsup : layerFinsuppMinSide p.1 + layerFinsuppMinSide p.2 ≤ layerFinsuppMinSide a := by
        rw [← hp]
        exact layerFinsuppMinSide_superadd p.1 p.2
      nlinarith
    have hpow2 : (2 : ℝ) ^ ((layerFinsuppMinSide p.1) ^ 2) *
        (2 : ℝ) ^ ((layerFinsuppMinSide p.2) ^ 2) ≤
        (2 : ℝ) ^ ((layerFinsuppMinSide a) ^ 2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hmin_le
    have hslow : layerFinsuppSlow p.1 + layerFinsuppSlow p.2 = layerFinsuppSlow a := by
      rw [← hp, layerFinsuppSlow_add]
    have hfast : layerFinsuppFastDegree p.1 + layerFinsuppFastDegree p.2 =
        layerFinsuppFastDegree a := by
      rw [← hp, layerFinsuppFastDegree_add]
    unfold layerFinsuppMajorant
    calc (laxFinsuppWeight p.1 * (2 : ℝ) ^ ((layerFinsuppMinSide p.1) ^ 2) *
            (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow p.1) * A ^ (layerFinsuppFastDegree p.1)) *
          (laxFinsuppWeight p.2 * (2 : ℝ) ^ ((layerFinsuppMinSide p.2) ^ 2) *
            (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow p.2) * A ^ (layerFinsuppFastDegree p.2))
        = (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) *
            ((2 : ℝ) ^ ((layerFinsuppMinSide p.1) ^ 2) *
              (2 : ℝ) ^ ((layerFinsuppMinSide p.2) ^ 2)) *
            ((C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow p.1 + layerFinsuppSlow p.2) *
              A ^ (layerFinsuppFastDegree p.1 + layerFinsuppFastDegree p.2)) := by
          rw [pow_add, pow_add]
          ring
      _ ≤ (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) *
            (2 : ℝ) ^ ((layerFinsuppMinSide a) ^ 2) *
            ((C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow a) * A ^ (layerFinsuppFastDegree a)) := by
          rw [hslow, hfast]
          have hw1 := laxFinsuppWeight_nonneg p.1
          have hw2 := laxFinsuppWeight_nonneg p.2
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hw1 hw2)) (by positivity)
      _ = (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) * tailFactor := by
          dsimp [tailFactor]
          ring
  calc ∑ p ∈ Finset.antidiagonal a,
        layerFinsuppMajorant S C₁ A J p.1 * layerFinsuppMajorant S C₁ A J p.2
      ≤ ∑ p ∈ Finset.antidiagonal a,
          (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) * tailFactor :=
        Finset.sum_le_sum hpoint
    _ = (∑ p ∈ Finset.antidiagonal a, laxFinsuppWeight p.1 * laxFinsuppWeight p.2) *
          tailFactor := (Finset.sum_mul _ _ _).symm
    _ ≤ laxFinsuppWeight a * tailFactor := by
        refine mul_le_mul_of_nonneg_right (sum_antidiagonal_laxFinsuppWeight a) ?_
        dsimp [tailFactor]
        positivity
    _ = layerFinsuppMajorant S C₁ A J a := by
        unfold layerFinsuppMajorant
        dsimp [tailFactor]
        ring

/-! ### Polynomial power bound under `layerFinsuppMajorant` -/

theorem norm_coeff_pow_succ_le_layerFinsuppMajorant
    (T : MvPolynomial (Fin (layerFastDimension S + 1)) ℂ)
    {C₁ A ε : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hε : 0 ≤ ε) (J : ℕ)
    (m : Fin (layerFastDimension S + 1) →₀ ℕ)
    (hT : ∀ b ≤ m, layerFinsuppFastDegree b < layerFinsuppFastDegree m →
      ‖T.coeff b‖ ≤ ε * layerFinsuppMajorant S C₁ A J b)
    (k : ℕ) (a : Fin (layerFastDimension S + 1) →₀ ℕ)
    (ha : a ≤ m) (hdeg : layerFinsuppFastDegree a < layerFinsuppFastDegree m) :
    ‖(T ^ (k + 1)).coeff a‖ ≤ ε ^ (k + 1) * layerFinsuppMajorant S C₁ A J a := by
  induction k generalizing a with
  | zero =>
    simpa using hT a ha hdeg
  | succ k ih =>
    rw [pow_succ T (k + 1), MvPolynomial.coeff_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ Finset.antidiagonal a, ‖(T ^ (k + 1)).coeff p.1 * T.coeff p.2‖
        ≤ ∑ p ∈ Finset.antidiagonal a,
            ε ^ (k + 2) *
              (layerFinsuppMajorant S C₁ A J p.1 * layerFinsuppMajorant S C₁ A J p.2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul]
          have hp_eq := Finset.mem_antidiagonal.mp hp
          have hp1_le : p.1 ≤ a := by rw [← hp_eq]; exact le_add_right le_rfl
          have hp2_le : p.2 ≤ a := by rw [← hp_eq]; exact le_add_left le_rfl
          have hb1 := ih p.1 (hp1_le.trans ha)
            ((layerFinsuppFastDegree_mono hp1_le).trans_lt hdeg)
          have hb2 := hT p.2 (hp2_le.trans ha)
            ((layerFinsuppFastDegree_mono hp2_le).trans_lt hdeg)
          have hpos1 := layerFinsuppMajorant_nonneg hC₁ hA J p.1
          have hpos2 := layerFinsuppMajorant_nonneg hC₁ hA J p.2
          calc ‖(T ^ (k + 1)).coeff p.1‖ * ‖T.coeff p.2‖
              ≤ (ε ^ (k + 1) * layerFinsuppMajorant S C₁ A J p.1) *
                  (ε * layerFinsuppMajorant S C₁ A J p.2) :=
                mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
            _ = ε ^ (k + 2) *
                  (layerFinsuppMajorant S C₁ A J p.1 * layerFinsuppMajorant S C₁ A J p.2) := by
                rw [pow_succ _ (k + 1)]
                ring
      _ = ε ^ (k + 2) *
            ∑ p ∈ Finset.antidiagonal a,
              layerFinsuppMajorant S C₁ A J p.1 * layerFinsuppMajorant S C₁ A J p.2 := by
          rw [← Finset.mul_sum]
      _ ≤ ε ^ (k + 2) * layerFinsuppMajorant S C₁ A J a :=
          mul_le_mul_of_nonneg_left (sum_antidiagonal_layerFinsuppMajorant hC₁ hA J a)
            (pow_nonneg hε _)

theorem norm_coeff_pow_le_layerFinsuppMajorant
    (T : MvPolynomial (Fin (layerFastDimension S + 1)) ℂ)
    {C₁ A ε : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hε : 0 ≤ ε) (J : ℕ)
    (m : Fin (layerFastDimension S + 1) →₀ ℕ)
    (hT : ∀ b ≤ m, layerFinsuppFastDegree b < layerFinsuppFastDegree m →
      ‖T.coeff b‖ ≤ ε * layerFinsuppMajorant S C₁ A J b)
    (l : ℕ) (a : Fin (layerFastDimension S + 1) →₀ ℕ)
    (ha : a ≤ m) (hdeg : layerFinsuppFastDegree a < layerFinsuppFastDegree m) :
    ‖(T ^ l).coeff a‖ ≤
      (16 : ℝ) ^ (layerFastDimension S + 1) * ε ^ l * layerFinsuppMajorant S C₁ A J a := by
  rcases l with _ | k
  · rw [pow_zero, pow_zero, mul_one, MvPolynomial.coeff_one]
    split_ifs with ha0
    · subst ha0
      rw [norm_one, mul_layerFinsuppMajorant_zero]
    · rw [norm_zero]
      have hpos := layerFinsuppMajorant_nonneg hC₁ hA J a
      positivity
  · have hsucc := norm_coeff_pow_succ_le_layerFinsuppMajorant T hC₁ hA hε J m hT k a ha hdeg
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (layerFastDimension S + 1) :=
      one_le_pow₀ (by norm_num)
    have hpos := layerFinsuppMajorant_nonneg hC₁ hA J a
    calc ‖(T ^ (k + 1)).coeff a‖
        ≤ 1 * (ε ^ (k + 1) * layerFinsuppMajorant S C₁ A J a) := by linarith
      _ ≤ (16 : ℝ) ^ (layerFastDimension S + 1) *
            (ε ^ (k + 1) * layerFinsuppMajorant S C₁ A J a) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = (16 : ℝ) ^ (layerFastDimension S + 1) * ε ^ (k + 1) *
            layerFinsuppMajorant S C₁ A J a := by ring

/-! ### Shift bound for `m - ν.erase (Fin.last _)` -/

theorem layerFinsuppSlow_erase_last (ν : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppSlow (ν.erase (Fin.last (layerFastDimension S))) = 0 := by
  simp [layerFinsuppSlow]

theorem layerFinsuppFast_erase_last (ν : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppFast (ν.erase (Fin.last (layerFastDimension S))) = layerFinsuppFast ν := by
  funext i
  simp [layerFinsuppFast, Fin.castSucc_ne_last]

theorem layerFinsuppFastDegree_erase_last (ν : Fin (layerFastDimension S + 1) →₀ ℕ) :
    layerFinsuppFastDegree (ν.erase (Fin.last (layerFastDimension S))) =
      layerFinsuppFastDegree ν := by
  simp [layerFinsuppFastDegree, layerFinsuppFast_erase_last]

theorem sum_erase_last_eq_fastDegree (ν : Fin (layerFastDimension S + 1) →₀ ℕ) :
    (∑ i : Fin (layerFastDimension S + 1), (ν.erase (Fin.last (layerFastDimension S))) i) =
      layerFinsuppFastDegree ν := by
  rw [sum_finsupp_eq_slow_add_fastDegree, layerFinsuppSlow_erase_last,
    layerFinsuppFastDegree_erase_last, zero_add]

theorem layerFinsuppMajorant_sub_erase_le {C₁ A : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 < A) (J : ℕ)
    {m ν : Fin (layerFastDimension S + 1) →₀ ℕ}
    (hf : ν.erase (Fin.last (layerFastDimension S)) ≤ m) :
    layerFinsuppMajorant S C₁ A J (m - ν.erase (Fin.last (layerFastDimension S))) ≤
      (4 * A⁻¹) ^ (layerFinsuppFastDegree ν) * layerFinsuppMajorant S C₁ A J m := by
  let f := ν.erase (Fin.last (layerFastDimension S))
  have hlax : laxFinsuppWeight (m - f) ≤
      (4 : ℝ) ^ (layerFinsuppFastDegree ν) * laxFinsuppWeight m := by
    simpa [f, sum_erase_last_eq_fastDegree] using laxFinsuppWeight_sub_le hf
  have hmin : (2 : ℝ) ^ ((layerFinsuppMinSide (m - f)) ^ 2) ≤
      (2 : ℝ) ^ ((layerFinsuppMinSide m) ^ 2) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hle : layerFinsuppMinSide (m - f) ≤ layerFinsuppMinSide m :=
      layerFinsuppMinSide_mono tsub_le_self
    nlinarith
  have hslow : layerFinsuppSlow (m - f) = layerFinsuppSlow m := by
    change m (Fin.last _) - f (Fin.last _) = m (Fin.last _)
    have : f (Fin.last (layerFastDimension S)) = 0 := layerFinsuppSlow_erase_last ν
    omega
  have hfast : A ^ (layerFinsuppFastDegree (m - f)) =
      (A⁻¹) ^ (layerFinsuppFastDegree ν) * A ^ (layerFinsuppFastDegree m) := by
    have hadd : (m - f) + f = m := tsub_add_cancel_of_le hf
    have hdeg : layerFinsuppFastDegree (m - f) + layerFinsuppFastDegree ν =
        layerFinsuppFastDegree m := by
      rw [← layerFinsuppFastDegree_erase_last ν, ← layerFinsuppFastDegree_add, hadd]
    have hA_ne : A ≠ 0 := hA.ne'
    rw [← hdeg, pow_add, inv_pow]
    field_simp
  unfold layerFinsuppMajorant
  rw [hslow, hfast]
  calc laxFinsuppWeight (m - f) * (2 : ℝ) ^ ((layerFinsuppMinSide (m - f)) ^ 2) *
        (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow m) *
        ((A⁻¹) ^ (layerFinsuppFastDegree ν) * A ^ (layerFinsuppFastDegree m))
      ≤ ((4 : ℝ) ^ (layerFinsuppFastDegree ν) * laxFinsuppWeight m) *
          (2 : ℝ) ^ ((layerFinsuppMinSide m) ^ 2) *
          (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow m) *
          ((A⁻¹) ^ (layerFinsuppFastDegree ν) * A ^ (layerFinsuppFastDegree m)) := by
        have hw := laxFinsuppWeight_nonneg m
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hlax hmin (by positivity) (by positivity))
            (by positivity)) (by positivity)
    _ = (4 * A⁻¹) ^ (layerFinsuppFastDegree ν) *
          (laxFinsuppWeight m * (2 : ℝ) ^ ((layerFinsuppMinSide m) ^ 2) *
            (C₁ * ((J : ℝ) + 1)) ^ (layerFinsuppSlow m) * A ^ (layerFinsuppFastDegree m)) := by
        rw [mul_pow]
        ring

/-! ### Finite geometric sum over `finiteFastPolynomial` support -/

theorem pow_le_two_mul_pow_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    {d : ℕ} (hd : 1 ≤ d) :
    r ^ d ≤ 2 * r * (1 / 2 : ℝ) ^ d := by
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  rw [hd_eq, pow_succ', pow_succ']
  calc r * r ^ (d - 1)
      ≤ r * (1 / 2 : ℝ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr (d - 1)) hr0
    _ = 2 * r * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) := by ring

theorem sum_range_pow_half_le (M : ℕ) :
    ∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a ≤ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => (1 / 2 : ℝ) ^ a)]
  exact sum_fin_pow_half_le M

theorem sum_support_pow_half_le {m : ℕ} (N : ℕ) (s : Finset (Fin m →₀ ℕ))
    (hs : ∀ ν ∈ s, (∑ i : Fin m, ν i) ≤ N) :
    ∑ ν ∈ s, (1 / 2 : ℝ) ^ (∑ i : Fin m, ν i) ≤ (2 : ℝ) ^ m := by
  have hprod_eq : ∀ ν : Fin m →₀ ℕ,
      (1 / 2 : ℝ) ^ (∑ i : Fin m, ν i) = ∏ i : Fin m, (1 / 2 : ℝ) ^ (ν i) :=
    fun ν => (Finset.prod_pow_eq_pow_sum _ _ _).symm
  simp_rw [hprod_eq]
  let P : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)
  have himg : Finset.image (fun ν : Fin m →₀ ℕ => (fun i : Fin m => ν i)) s ⊆ P := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨ν, hν, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (ν j)) (Finset.mem_univ i)).trans (hs ν hν)
  have hinj : Set.InjOn (fun ν : Fin m →₀ ℕ => (fun i : Fin m => ν i)) s := by
    intro ν₁ _ ν₂ _ h
    ext i
    exact congrFun h i
  calc ∑ ν ∈ s, ∏ i : Fin m, (1 / 2 : ℝ) ^ (ν i)
      = ∑ g ∈ Finset.image (fun ν : Fin m →₀ ℕ => (fun i : Fin m => ν i)) s,
          ∏ i : Fin m, (1 / 2 : ℝ) ^ (g i) :=
        (Finset.sum_image (f := fun g : Fin m → ℕ => ∏ i : Fin m, (1 / 2 : ℝ) ^ (g i))
          hinj).symm
    _ ≤ ∑ g ∈ P, ∏ i : Fin m, (1 / 2 : ℝ) ^ (g i) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun g _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ i : Fin m, ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a :=
        (Finset.prod_univ_sum (t := fun _ : Fin m => Finset.range (N + 1))
          (f := fun (_ : Fin m) (a : ℕ) => (1 / 2 : ℝ) ^ a)).symm
    _ ≤ ∏ _i : Fin m, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun _ _ => sum_range_pow_half_le (N + 1))
    _ = (2 : ℝ) ^ m := by simp

/-! ### Bound for `layerComposition` -/

private theorem eval₂_lastSubst_monomial {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    (eval₂Hom C (lastSubst T) (monomial ν c)) =
      monomial (ν.erase (Fin.last n)) c * T ^ ν (Fin.last n) := by
  classical
  let f := ν.erase (Fin.last n)
  have hmon : monomial f c =
      C c * ∏ i : Fin n, X (Fin.castSucc i) ^ ν (Fin.castSucc i) := by
    rw [monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => X i ^ e) (by intro i; simp)]
    rw [Fin.prod_univ_castSucc]
    simp [f, Fin.castSucc_ne_last]
  calc
    (eval₂Hom C (lastSubst T) (monomial ν c)) =
        C c * (∏ i : Fin n, X (Fin.castSucc i) ^ ν (Fin.castSucc i)) *
          T ^ ν (Fin.last n) := by
      rw [coe_eval₂Hom, eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => lastSubst T i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp [lastSubst]
      ac_rfl
    _ = monomial f c * T ^ ν (Fin.last n) := by
      rw [← hmon]

theorem norm_layerComposition_le_layerMajorantWeight (R : LayerRectification S)
    {t : LayerFormalArray S} {C₁ A ε : ℝ}
    (hC₁ : 0 ≤ C₁) (hA : 0 < A) (hε : 0 ≤ ε)
    (hε_jet : layerJetGrowth R * ε ≤ 1 / 2)
    (hA_jet : 4 * layerJetGrowth R * A⁻¹ ≤ 1 / 2)
    {J j : ℕ} {μ : LayerFastIndex S}
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerFormalRoom R)
    (ht_bound : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
      layerMinSideDegree S μ' ≤ layerMinSideDegree S μ →
      ‖t j' μ' x‖ ≤ ε * layerMajorantWeight S C₁ A J j' μ') :
    ‖layerComposition R t j μ x‖ ≤
      (2 * R.bound * (32 : ℝ) ^ (layerFastDimension S + 1) * (4 * layerJetGrowth R * A⁻¹)) *
        layerMajorantWeight S C₁ A J j μ := by
  classical
  let n := layerFastDimension S
  let N := j + additiveFastDegree μ
  let T := layerFormalPolynomial S t N x
  let W := finiteFastPolynomial N (layerFieldTaylor R x)
  let m := Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)
  let r_A := 4 * layerJetGrowth R * A⁻¹
  have hr_A_pos : 0 < r_A := by
    dsimp [r_A]
    have := layerJetGrowth_pos R
    positivity
  have hT_coeff : ∀ b ≤ m, layerFinsuppFastDegree b < layerFinsuppFastDegree m →
      ‖T.coeff b‖ ≤ ε * layerFinsuppMajorant S C₁ A J b := by
    intro b hbm hdeg
    dsimp [T]
    rw [layerFormalPolynomial_coeff]
    split_ifs with hbN
    · rw [layerFinsuppMajorant_eq_layerMajorantWeight]
      refine ht_bound (layerFinsuppSlow b) (layerFinsuppFast b) ?_ ?_ ?_
      · simpa [m] using layerFinsuppSlow_mono hbm
      · simpa [m, layerFinsuppFastDegree] using hdeg
      · simpa [m, layerFinsuppMinSide] using layerFinsuppMinSide_mono hbm
    · rw [norm_zero]
      have := layerFinsuppMajorant_nonneg hC₁ hA.le J b
      positivity
  have hW_deg : ∀ ν ∈ W.support, (∑ i : Fin (n + 1), ν i) ≤ N := by
    intro ν hν
    rw [MvPolynomial.mem_support_iff, finiteFastPolynomial_coeff] at hν
    by_contra hlt
    exact hν (ite_eq_right_iff.mpr fun h => (hlt h).elim)
  have hterm : ∀ ν ∈ W.support,
      ‖((eval₂Hom C (lastSubst T)) (monomial ν (W.coeff ν))).coeff m‖ ≤
        (2 * R.bound * (16 : ℝ) ^ (n + 1) * r_A * layerFinsuppMajorant S C₁ A J m) *
          (1 / 2 : ℝ) ^ (∑ i : Fin (n + 1), ν i) := by
    intro ν hν
    let f := ν.erase (Fin.last n)
    rw [eval₂_lastSubst_monomial, coeff_monomial_mul']
    split_ifs with hf
    · rw [norm_mul]
      have hν_N := hW_deg ν hν
      have hW_val : W.coeff ν = layerFieldTaylor R x (fun i => ν i) := by
        dsimp [W]
        rw [finiteFastPolynomial_coeff, ite_eq_left_iff.mpr fun h => (h hν_N).elim]
      have hW_norm : ‖W.coeff ν‖ ≤ R.bound * (layerJetGrowth R) ^ (∑ i : Fin (n + 1), ν i) := by
        rw [hW_val]
        exact norm_layerFieldTaylor_le R hx (fun i => ν i)
      obtain ⟨i₀, hi₀⟩ := layerFieldTaylor_support_fast R hx N ν hν
      have hfast_pos : 1 ≤ layerFinsuppFastDegree ν := by
        have hle : ν (Fin.castSucc i₀) ≤ layerFinsuppFastDegree ν :=
          Finset.single_le_sum (f := fun j : Fin n => ν (Fin.castSucc j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have hdeg_lt : layerFinsuppFastDegree (m - f) < layerFinsuppFastDegree m := by
        have hadd : (m - f) + f = m := tsub_add_cancel_of_le hf
        have hdeg_eq : layerFinsuppFastDegree (m - f) + layerFinsuppFastDegree ν =
            layerFinsuppFastDegree m := by
          rw [← layerFinsuppFastDegree_erase_last ν, ← layerFinsuppFastDegree_add, hadd]
        omega
      have hT_pow := norm_coeff_pow_le_layerFinsuppMajorant T hC₁ hA.le hε J m hT_coeff
        (ν (Fin.last n)) (m - f) tsub_le_self hdeg_lt
      have hsub := layerFinsuppMajorant_sub_erase_le hC₁ hA J hf
      have hmaj_pos := layerFinsuppMajorant_nonneg hC₁ hA.le J m
      have hb_pos := R.bound_positive
      have hg_pos := layerJetGrowth_pos R
      have hsum_ν : (∑ i : Fin (n + 1), ν i) = ν (Fin.last n) + layerFinsuppFastDegree ν :=
        sum_finsupp_eq_slow_add_fastDegree ν
      have hslow_pow : (layerJetGrowth R * ε) ^ (ν (Fin.last n)) ≤
          (1 / 2 : ℝ) ^ (ν (Fin.last n)) :=
        pow_le_pow_left₀ (by positivity) hε_jet _
      have hfast_pow : r_A ^ (layerFinsuppFastDegree ν) ≤
          2 * r_A * (1 / 2 : ℝ) ^ (layerFinsuppFastDegree ν) :=
        pow_le_two_mul_pow_half hr_A_pos.le hA_jet hfast_pos
      calc ‖W.coeff ν‖ * ‖(T ^ (ν (Fin.last n))).coeff (m - f)‖
          ≤ (R.bound * (layerJetGrowth R) ^ (∑ i : Fin (n + 1), ν i)) *
              ((16 : ℝ) ^ (n + 1) * ε ^ (ν (Fin.last n)) *
                ((4 * A⁻¹) ^ (layerFinsuppFastDegree ν) * layerFinsuppMajorant S C₁ A J m)) := by
            refine mul_le_mul hW_norm ?_ (norm_nonneg _) (by positivity)
            exact hT_pow.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ = (R.bound * (16 : ℝ) ^ (n + 1) * layerFinsuppMajorant S C₁ A J m) *
              ((layerJetGrowth R * ε) ^ (ν (Fin.last n)) *
                r_A ^ (layerFinsuppFastDegree ν)) := by
            dsimp [r_A]
            rw [hsum_ν, pow_add, mul_pow, mul_pow]
            ring
        _ ≤ (R.bound * (16 : ℝ) ^ (n + 1) * layerFinsuppMajorant S C₁ A J m) *
              ((1 / 2 : ℝ) ^ (ν (Fin.last n)) *
                (2 * r_A * (1 / 2 : ℝ) ^ (layerFinsuppFastDegree ν))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hslow_pow hfast_pow (by positivity) (by positivity)
        _ = (2 * R.bound * (16 : ℝ) ^ (n + 1) * r_A * layerFinsuppMajorant S C₁ A J m) *
              (1 / 2 : ℝ) ^ (∑ i : Fin (n + 1), ν i) := by
            rw [hsum_ν, pow_add]
            ring
    · rw [norm_zero]
      have hb_pos := R.bound_positive
      have hmaj_pos := layerFinsuppMajorant_nonneg hC₁ hA.le J m
      positivity
  rw [layerComposition_eq_lastSubst]
  change ‖((eval₂Hom C (lastSubst T)) W).coeff m‖ ≤ _
  conv_lhs => rw [W.as_sum, map_sum, coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν ∈ W.support, ‖((eval₂Hom C (lastSubst T)) (monomial ν (W.coeff ν))).coeff m‖
      ≤ ∑ ν ∈ W.support,
          (2 * R.bound * (16 : ℝ) ^ (n + 1) * r_A * layerFinsuppMajorant S C₁ A J m) *
            (1 / 2 : ℝ) ^ (∑ i : Fin (n + 1), ν i) :=
        Finset.sum_le_sum hterm
    _ = (2 * R.bound * (16 : ℝ) ^ (n + 1) * r_A * layerFinsuppMajorant S C₁ A J m) *
          ∑ ν ∈ W.support, (1 / 2 : ℝ) ^ (∑ i : Fin (n + 1), ν i) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * R.bound * (16 : ℝ) ^ (n + 1) * r_A * layerFinsuppMajorant S C₁ A J m) *
          (2 : ℝ) ^ (n + 1) := by
        have hb_pos := R.bound_positive
        have hmaj_pos := layerFinsuppMajorant_nonneg hC₁ hA.le J m
        refine mul_le_mul_of_nonneg_left (sum_support_pow_half_le N W.support hW_deg)
          (by positivity)
    _ = (2 * R.bound * (32 : ℝ) ^ (n + 1) * r_A) * layerMajorantWeight S C₁ A J j μ := by
        dsimp [layerMajorantWeight, m]
        have h32 : (16 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = (32 : ℝ) ^ (n + 1) := by
          rw [← mul_pow]; norm_num
        linear_combination (2 * R.bound * r_A * layerFinsuppMajorant S C₁ A J m) * h32

/-! ### Bound for `layerDriftProduct` -/

theorem norm_layerDriftProduct_le_layerMajorantWeight (R : LayerRectification S)
    {t C : LayerFormalArray S} {C₁ A ε : ℝ}
    (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    {J j : ℕ} {μ : LayerFastIndex S}
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ layerStepBox R J j (layerMinSideDegree S μ))
    (ht_anal : ∀ j' μ', AnalyticOnNhd ℂ (t j' μ') (layerFormalRoom R))
    (ht_zero : ∀ j', ∀ y ∈ layerFormalRoom R, t j' 0 y = 0)
    (hC_support : ∀ j' μ',
      layerLeftCharge S μ' = 0 ∨ layerImbalance S μ' ≠ 0 → C j' μ' x = 0)
    (ht_bound : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
      ∀ y ∈ layerStepBox R J j' (layerMinSideDegree S μ'),
        ‖t j' μ' y‖ ≤ ε * layerMajorantWeight S C₁ A J j' μ')
    (hC_bound : ∀ j' μ', j' ≤ j → additiveFastDegree μ' < additiveFastDegree μ →
      layerMinSideDegree S μ' ≤ layerMinSideDegree S μ →
      ‖C j' μ' x‖ ≤ ε * layerMajorantWeight S C₁ A J j' μ') :
    ‖layerDriftProduct S t C j μ x‖ ≤
      ((16 * (R.stateRadius)⁻¹) * ε ^ 2) * layerMajorantWeight S C₁ A J j μ := by
  let n := layerFastDimension S
  let N := j + additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm (layerFormalIndex S j μ)
  have hm_sum : (∑ i : Fin (n + 1), m i) = N := layerFormalIndex_sum j μ
  let tailFactor : ℝ :=
    (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
      (C₁ * ((J : ℝ) + 1)) ^ j *
      A ^ (additiveFastDegree μ)
  have hpoint : ∀ p ∈ Finset.antidiagonal m,
      ‖(layerFormalPolynomial S (fun a ν y => deriv (fun z => t a ν (y.1, z, y.2.2)) y.2.1) N x).coeff p.1 *
        (layerFormalPolynomial S C N x).coeff p.2‖ ≤
        ((16 * (R.stateRadius)⁻¹) * ε ^ 2) *
          (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) * tailFactor := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hp1_le : p.1 ≤ m := by rw [← hp]; exact le_add_right le_rfl
    have hp2_le : p.2 ≤ m := by rw [← hp]; exact le_add_left le_rfl
    have hp1_sum : (∑ i : Fin (n + 1), p.1 i) ≤ N :=
      (Finset.sum_le_sum fun i _ => hp1_le i).trans_eq hm_sum
    have hp2_sum : (∑ i : Fin (n + 1), p.2 i) ≤ N :=
      (Finset.sum_le_sum fun i _ => hp2_le i).trans_eq hm_sum
    rw [layerFormalPolynomial_coeff, layerFormalPolynomial_coeff,
      ite_eq_left_iff.mpr fun h => (h hp1_sum).elim,
      ite_eq_left_iff.mpr fun h => (h hp2_sum).elim, norm_mul]
    let j₁ := layerFinsuppSlow p.1
    let μ₁ := layerFinsuppFast p.1
    let j₂ := layerFinsuppSlow p.2
    let μ₂ := layerFinsuppFast p.2
    change ‖deriv (fun z => t j₁ μ₁ (x.1, z, x.2.2)) x.2.1‖ * ‖C j₂ μ₂ x‖ ≤ _
    have hs_pos := R.state_positive
    have hw1 := laxFinsuppWeight_nonneg p.1
    have hw2 := laxFinsuppWeight_nonneg p.2
    have htail_nonneg : 0 ≤ tailFactor := by
      dsimp [tailFactor]
      positivity
    by_cases hbal : layerImbalance S μ₂ = 0 ∧ layerLeftCharge S μ₂ ≠ 0
    · by_cases hμ₁ : μ₁ = 0
      · have hderiv0 : deriv (fun z => t j₁ μ₁ (x.1, z, x.2.2)) x.2.1 = 0 := by
          rw [hμ₁]
          have hmem : x ∈ layerFormalRoom R :=
            layerStepBox_subset_layerFormalRoom R J j (layerMinSideDegree S μ) hx
          have hev : (fun z => t j₁ 0 (x.1, z, x.2.2)) =ᶠ[nhds x.2.1] fun _ => 0 := by
            have hopen : IsOpen {z : ℂ | (x.1, z, x.2.2) ∈ layerFormalRoom R} :=
              (oneRateBox_isOpen _ _ _ _ _).preimage
                (continuous_const.prodMk (continuous_id.prodMk continuous_const))
            exact Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨{z : ℂ | (x.1, z, x.2.2) ∈ layerFormalRoom R},
               hopen.mem_nhds hmem, fun z hz => ht_zero j₁ (x.1, z, x.2.2) hz⟩
          rw [hev.deriv_eq, deriv_const]
        rw [hderiv0, norm_zero, zero_mul]
        positivity
      · have hk₂ : 1 ≤ layerMinSideDegree S μ₂ :=
          layerMinSideDegree_pos_of_balanced S μ₂ hbal.1 hbal.2
        have hdeg₁_pos : 0 < additiveFastDegree μ₁ :=
          additiveFastDegree_pos_of_ne_zero hμ₁
        have hdeg₂_pos : 1 ≤ additiveFastDegree μ₂ :=
          hk₂.trans (layerMinSideDegree_le_additiveFastDegree S μ₂)
        have hslow_sum : j₁ + j₂ = j := by
          have := congrArg layerFinsuppSlow hp
          simpa [j₁, j₂, m, layerFinsuppSlow_add] using this
        have hfast_sum : additiveFastDegree μ₁ + additiveFastDegree μ₂ = additiveFastDegree μ := by
          have := congrArg layerFinsuppFastDegree hp
          rw [layerFinsuppFastDegree_add] at this
          simpa [μ₁, μ₂, m, layerFinsuppFastDegree] using this
        have hk_sum : layerMinSideDegree S μ₁ + layerMinSideDegree S μ₂ ≤ layerMinSideDegree S μ := by
          have := layerFinsuppMinSide_superadd p.1 p.2
          rw [hp] at this
          simpa [μ₁, μ₂, m, layerFinsuppMinSide] using this
        have hx₁ : x ∈ layerStepBox R J j₁ (layerMinSideDegree S μ₁ + 1) :=
          layerStepBox_mono R (by omega) (by omega) hx
        have hderiv_le : ‖deriv (fun z => t j₁ μ₁ (x.1, z, x.2.2)) x.2.1‖ ≤
            (16 * (R.stateRadius)⁻¹) * (2 : ℝ) ^ (layerMinSideDegree S μ₁) *
              (ε * layerMajorantWeight S C₁ A J j₁ μ₁) :=
          norm_stateDeriv_le_of_layerStepBox R (ht_anal j₁ μ₁)
            (ht_bound j₁ μ₁ (by omega) (by omega)) hx₁
        have hC_le : ‖C j₂ μ₂ x‖ ≤ ε * layerMajorantWeight S C₁ A J j₂ μ₂ :=
          hC_bound j₂ μ₂ (by omega) (by omega) (by omega)
        have hmaj₁_eq : layerMajorantWeight S C₁ A J j₁ μ₁ =
            laxFinsuppWeight p.1 * (2 : ℝ) ^ ((layerMinSideDegree S μ₁) ^ 2) *
              (C₁ * ((J : ℝ) + 1)) ^ j₁ * A ^ (additiveFastDegree μ₁) := by
          rw [← layerFinsuppMajorant_eq_layerMajorantWeight]
          rfl
        have hmaj₂_eq : layerMajorantWeight S C₁ A J j₂ μ₂ =
            laxFinsuppWeight p.2 * (2 : ℝ) ^ ((layerMinSideDegree S μ₂) ^ 2) *
              (C₁ * ((J : ℝ) + 1)) ^ j₂ * A ^ (additiveFastDegree μ₂) := by
          rw [← layerFinsuppMajorant_eq_layerMajorantWeight]
          rfl
        have habsorb := drift_pow_two_absorb hk₂ hk_sum
        have hmaj₂_nonneg : 0 ≤ layerMajorantWeight S C₁ A J j₂ μ₂ :=
          by rw [← layerFinsuppMajorant_eq_layerMajorantWeight]; exact layerFinsuppMajorant_nonneg hC₁ hA J p.2
        have hmaj₁_nonneg : 0 ≤ layerMajorantWeight S C₁ A J j₁ μ₁ :=
          by rw [← layerFinsuppMajorant_eq_layerMajorantWeight]; exact layerFinsuppMajorant_nonneg hC₁ hA J p.1
        calc ‖deriv (fun z => t j₁ μ₁ (x.1, z, x.2.2)) x.2.1‖ * ‖C j₂ μ₂ x‖
            ≤ ((16 * (R.stateRadius)⁻¹) * (2 : ℝ) ^ (layerMinSideDegree S μ₁) *
                (ε * layerMajorantWeight S C₁ A J j₁ μ₁)) *
              (ε * layerMajorantWeight S C₁ A J j₂ μ₂) :=
              mul_le_mul hderiv_le hC_le (norm_nonneg _) (by positivity)
          _ = ((16 * (R.stateRadius)⁻¹) * ε ^ 2) *
                (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) *
                ((2 : ℝ) ^ (layerMinSideDegree S μ₁) *
                  (2 : ℝ) ^ ((layerMinSideDegree S μ₁) ^ 2) *
                  (2 : ℝ) ^ ((layerMinSideDegree S μ₂) ^ 2)) *
                ((C₁ * ((J : ℝ) + 1)) ^ (j₁ + j₂) *
                  A ^ (additiveFastDegree μ₁ + additiveFastDegree μ₂)) := by
              rw [hmaj₁_eq, hmaj₂_eq, pow_add, pow_add]
              ring
          _ ≤ ((16 * (R.stateRadius)⁻¹) * ε ^ 2) *
                (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) *
                (2 : ℝ) ^ ((layerMinSideDegree S μ) ^ 2) *
                ((C₁ * ((J : ℝ) + 1)) ^ j * A ^ (additiveFastDegree μ)) := by
              rw [hslow_sum, hfast_sum]
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = ((16 * (R.stateRadius)⁻¹) * ε ^ 2) *
                (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) * tailFactor := by
              dsimp [tailFactor]
              ring
    · have hC0 : C j₂ μ₂ x = 0 := by
        apply hC_support j₂ μ₂
        by_contra hnot
        push Not at hnot
        exact hbal ⟨hnot.2, hnot.1⟩
      rw [hC0, norm_zero, mul_zero]
      positivity
  unfold layerDriftProduct
  rw [MvPolynomial.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hs_pos := R.state_positive
  have htail_nonneg : 0 ≤ tailFactor := by
    dsimp [tailFactor]
    positivity
  calc ∑ p ∈ Finset.antidiagonal m,
        ‖(layerFormalPolynomial S (fun a ν y => deriv (fun z => t a ν (y.1, z, y.2.2)) y.2.1) N x).coeff p.1 *
          (layerFormalPolynomial S C N x).coeff p.2‖
      ≤ ∑ p ∈ Finset.antidiagonal m,
          ((16 * (R.stateRadius)⁻¹) * ε ^ 2) *
            (laxFinsuppWeight p.1 * laxFinsuppWeight p.2) * tailFactor :=
        Finset.sum_le_sum hpoint
    _ = ((16 * (R.stateRadius)⁻¹) * ε ^ 2) *
          (∑ p ∈ Finset.antidiagonal m, laxFinsuppWeight p.1 * laxFinsuppWeight p.2) *
          tailFactor := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ((16 * (R.stateRadius)⁻¹) * ε ^ 2) * laxFinsuppWeight m * tailFactor := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_antidiagonal_laxFinsuppWeight m) (by positivity))
          htail_nonneg
    _ = ((16 * (R.stateRadius)⁻¹) * ε ^ 2) * layerMajorantWeight S C₁ A J j μ := by
        rw [layerMajorantWeight_eq]
        dsimp [m, tailFactor]
        ring

end Hilbert16.OneRateLayers
