import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.CompositionDifference
import Hilbert16.AdditiveB.Pending.DriftDifference
import Hilbert16.AdditiveB.Pending.ResidualFieldCauchy
import Hilbert16.AdditiveB.Pending.ResidualPureIncrement
import Hilbert16.AdditiveB.Pending.SquareKernel
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.DriftPositiveBalancedCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.TransformConstantZero
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Differences from a comparison family on a square, index by index -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Topology
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! ## Coefficients of the real fast polynomials -/

private theorem realFastPolynomial_coeff {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem realFastPolynomial_coeff_nonneg {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ)
    (hc : ∀ ν, 0 ≤ c ν) (m : Fin n →₀ ℕ) :
    0 ≤ (realFastPolynomial N c).coeff m := by
  rw [realFastPolynomial_coeff]
  split_ifs with h
  · exact hc _
  · exact le_rfl

private theorem coeff_mul_nonneg {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hP p.1) (hQ p.2)

private theorem coeff_pow_nonneg {n : ℕ} (T : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (k : ℕ) (m : Fin n →₀ ℕ) :
    0 ≤ (T ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg (T ^ k) T ih hT m

private theorem coeff_add' {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by simp [AddMonoidAlgebra.coeff_add]

private theorem realFastPolynomial_add {n : ℕ} (N : ℕ) (a a' : (Fin n → ℕ) → ℝ) :
    realFastPolynomial N (fun ν => a ν + a' ν) =
      realFastPolynomial N a + realFastPolynomial N a' := by
  dsimp [realFastPolynomial]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ν _ => map_add (MvPolynomial.monomial _) _ _

private theorem realFastPolynomial_const_mul {n : ℕ} (N : ℕ) (t : ℝ) (a : (Fin n → ℕ) → ℝ) :
    realFastPolynomial N (fun ν => t * a ν) =
      MvPolynomial.C t * realFastPolynomial N a := by
  dsimp [realFastPolynomial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.C_mul_monomial]

/-! ## Linearity of the composition and drift majorants in the difference slot -/

private theorem eval₂_last_monomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    dsimp [g]
    split_ifs with h
    · rfl
    · exact (h i.isLt).elim
  have hlast : g (Fin.last n) = P := by
    dsimp [g]
    split_ifs with h
    · exact (lt_irrefl n h).elim
    · rfl
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem eval₂_slots_coeff_nonneg {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℝ)
    (hQ : ∀ m, 0 ≤ Q.coeff m) (N : ℕ) (β : (Fin n → ℕ) → ℝ) (hβ : ∀ ν, 0 ≤ β ν)
    (m : Fin n →₀ ℕ) :
    0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β) Q).coeff m := by
  classical
  rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_nonneg
  intro s _
  rw [eval₂_last_monomial (realFastPolynomial N β) s (Q.coeff s)]
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · exact mul_nonneg (hQ s) (coeff_pow_nonneg _ (realFastPolynomial_coeff_nonneg N β hβ) _ _)
  · exact le_rfl

private theorem residualDriftMajorant_const_mul_add {S : AdditiveBSpec} (t : ℝ)
    (δ₁ δ₂ βc : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S (fun ν => t * δ₁ ν + δ₂ ν) βc μ =
      t * residualDriftMajorant S δ₁ βc μ + residualDriftMajorant S δ₂ βc μ := by
  dsimp [residualDriftMajorant]
  rw [realFastPolynomial_add, realFastPolynomial_const_mul, add_mul, mul_assoc,
    coeff_add', MvPolynomial.coeff_C_mul]

private theorem residualDriftMajorant_const_mul_add_r {S : AdditiveBSpec} (t : ℝ)
    (β' δc₁ δc₂ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β' (fun ν => t * δc₁ ν + δc₂ ν) μ =
      t * residualDriftMajorant S β' δc₁ μ + residualDriftMajorant S β' δc₂ μ := by
  dsimp [residualDriftMajorant]
  rw [realFastPolynomial_add, realFastPolynomial_const_mul, mul_add, ← mul_assoc,
    mul_comm (realFastPolynomial _ β') (MvPolynomial.C t), mul_assoc,
    coeff_add', MvPolynomial.coeff_C_mul]

private theorem residualCompositionLinear_const_mul_add {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (t : ℝ)
    (β δ₁ δ₂ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualCompositionLinear S F β (fun ν => t * δ₁ ν + δ₂ ν) μ =
      t * residualCompositionLinear S F β δ₁ μ + residualCompositionLinear S F β δ₂ μ := by
  dsimp [residualCompositionLinear]
  rw [realFastPolynomial_add, realFastPolynomial_const_mul, mul_add, ← mul_assoc,
    mul_comm _ (MvPolynomial.C t), mul_assoc, coeff_add', MvPolynomial.coeff_C_mul]

/-! ## Nonnegativity of the majorants and of the forced recursive bound -/

private theorem residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  dsimp [residualFieldMajorant]
  split_ifs with h
  · exact le_rfl
  · have hb : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hcc : 0 ≤ residualCauchyConstant S := by
      dsimp [residualCauchyConstant]
      positivity
    have hpr : 0 ≤ S.profileRadius := S.profileRadius_positive.le
    have hsr : 0 ≤ S.stateRadius := S.stateRadius_positive.le
    positivity

private theorem residualDriftMajorant_nonneg {S : AdditiveBSpec} (β βc : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (hβc : ∀ ν, 0 ≤ βc ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualDriftMajorant S β βc μ := by
  exact coeff_mul_nonneg _ _ (realFastPolynomial_coeff_nonneg _ β hβ)
    (realFastPolynomial_coeff_nonneg _ βc hβc) _

private theorem residualCompositionLinear_nonneg {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (β δ : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν)
    (μ : AdditiveFastIndex S) :
    0 ≤ residualCompositionLinear S F β δ μ := by
  dsimp [residualCompositionLinear]
  refine coeff_mul_nonneg _ _ ?_ (realFastPolynomial_coeff_nonneg _ δ hδ) _
  intro m
  refine eval₂_slots_coeff_nonneg _ (fun m' => ?_) _ β hβ m
  rw [MvPolynomial.coeff_pderiv]
  exact mul_nonneg (realFastPolynomial_coeff_nonneg _ F hF _) (by positivity)

private theorem residualForcedDifferenceBound_nonneg {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (hB0 : ∀ μ, 0 ≤ B0 μ)
    (hB0c : ∀ μ, 0 ≤ B0c μ) (hβ : ∀ μ, 0 ≤ β μ) (hβc : ∀ μ, 0 ≤ βc μ)
    (hβ' : ∀ μ, 0 ≤ β' μ) (μ : AdditiveFastIndex S) :
    0 ≤ (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).1 ∧
      0 ≤ (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
    have hδ : ∀ ν, 0 ≤ (if h : ν < μ then
        (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) := by
      intro ν
      split_ifs with h
      · exact (ih ν h).1
      · exact le_rfl
    have hδc : ∀ ν, 0 ≤ (if h : ν < μ then
        (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).2 else 0) := by
      intro ν
      split_ifs with h
      · exact (ih ν h).2
      · exact le_rfl
    have hcomp : 0 ≤ residualCompositionLinear S F β
        (fun ν => if h : ν < μ then
          (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) μ :=
      residualCompositionLinear_nonneg F hF β _ hβ hδ μ
    have hdrift : 0 ≤ cauchy μ * residualDriftMajorant S
        (fun ν => if h : ν < μ then
          (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) βc μ +
        residualDriftMajorant S β'
          (fun ν => if h : ν < μ then
            (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).2 else 0) μ :=
      add_nonneg (mul_nonneg (hc μ) (residualDriftMajorant_nonneg _ βc hδ hβc μ))
        (residualDriftMajorant_nonneg β' _ hβ' hδc μ)
    rw [residualForcedDifferenceBound, WellFounded.fix_eq]
    dsimp only
    constructor
    · split_ifs with h
      · exact mul_nonneg (hJ μ) (add_nonneg (add_nonneg (hB0 μ) hcomp) hdrift)
      · exact le_rfl
    · split_ifs with h
      · exact add_nonneg (hB0c μ) hcomp
      · exact le_rfl

/-! ## Monotonicity of the composition majorant in the coefficient bound -/

private theorem realFastPolynomial_coeff_le {n : ℕ} (N : ℕ) (c c' : (Fin n → ℕ) → ℝ)
    (hc : ∀ ν, c ν ≤ c' ν) (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m ≤ (realFastPolynomial N c').coeff m := by
  rw [realFastPolynomial_coeff, realFastPolynomial_coeff]
  split_ifs with h
  · exact hc _
  · exact le_rfl

private theorem coeff_mul_le {n : ℕ} (P P' Q Q' : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, P.coeff m ≤ P'.coeff m) (hQ : ∀ m, Q.coeff m ≤ Q'.coeff m)
    (hP'₀ : ∀ m, 0 ≤ P'.coeff m) (hQ₀ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    (P * Q).coeff m ≤ (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul (hP p.1) (hQ p.2) (hQ₀ p.2) (hP'₀ p.1)

private theorem coeff_pow_le {n : ℕ} (T T' : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, T.coeff m ≤ T'.coeff m) (hT₀ : ∀ m, 0 ≤ T.coeff m)
    (hT'₀ : ∀ m, 0 ≤ T'.coeff m) (k : ℕ) (m : Fin n →₀ ℕ) :
    (T ^ k).coeff m ≤ (T' ^ k).coeff m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_le (T ^ k) (T' ^ k) T T' ih hT
      (fun m => coeff_pow_nonneg T' hT'₀ k m) hT₀ m

private theorem eval₂_slots_coeff_le {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℝ)
    (hQ₀ : ∀ m, 0 ≤ Q.coeff m) (N : ℕ) (β β' : (Fin n → ℕ) → ℝ)
    (hβ : ∀ ν, β ν ≤ β' ν) (hβ₀ : ∀ ν, 0 ≤ β ν) (hβ'₀ : ∀ ν, 0 ≤ β' ν)
    (m : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β) Q).coeff m ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β') Q).coeff m := by
  classical
  rw [Q.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [eval₂_last_monomial (realFastPolynomial N β) s (Q.coeff s),
    eval₂_last_monomial (realFastPolynomial N β') s (Q.coeff s),
    MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · exact mul_le_mul (le_refl _)
      (coeff_pow_le _ _ (realFastPolynomial_coeff_le N β β' hβ)
        (realFastPolynomial_coeff_nonneg N β hβ₀)
        (realFastPolynomial_coeff_nonneg N β' hβ'₀) _ _)
      (coeff_pow_nonneg _ (realFastPolynomial_coeff_nonneg N β hβ₀) _ _) (hQ₀ s)
  · exact le_rfl

open Classical in
private theorem residualCompositionLinear_le {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (β₁ β₂ δ : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, β₁ ν ≤ β₂ ν) (hβ₁ : ∀ ν, 0 ≤ β₁ ν) (hβ₂ : ∀ ν, 0 ≤ β₂ ν)
    (hδ : ∀ ν, 0 ≤ δ ν) (μ : AdditiveFastIndex S) :
    residualCompositionLinear S F β₁ δ μ ≤ residualCompositionLinear S F β₂ δ μ := by
  have hp0 : ∀ m, 0 ≤ (MvPolynomial.pderiv (Fin.last (S.left.count + S.right.count))
      (realFastPolynomial (additiveFastDegree μ) F)).coeff m := by
    intro m
    rw [MvPolynomial.coeff_pderiv]
    exact mul_nonneg (realFastPolynomial_coeff_nonneg _ F hF _) (by positivity)
  dsimp only [residualCompositionLinear]
  refine coeff_mul_le _ _ _ _ ?_ (fun m => le_refl _) ?_ (realFastPolynomial_coeff_nonneg _ δ hδ) _
  · intro m
    exact eval₂_slots_coeff_le _ hp0 (additiveFastDegree μ) β₁ β₂ hβ hβ₁ hβ₂ m
  · intro m
    exact eval₂_slots_coeff_nonneg _ hp0 (additiveFastDegree μ) β₂ hβ₂ m


/-! ## Unfolding the forced recursive bound -/

open Classical in
private theorem residualForcedDifferenceBound_fst {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).1 =
      if additiveImbalance S μ ≠ 0 then
        J μ * (B0 μ + residualCompositionLinear S F β
            (fun ν => if ν < μ then
              (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) μ +
          (cauchy μ * residualDriftMajorant S
            (fun ν => if ν < μ then
              (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) βc μ +
          residualDriftMajorant S β'
            (fun ν => if ν < μ then
              (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).2 else 0) μ))
      else 0 := by
  rw [residualForcedDifferenceBound, WellFounded.fix_eq]
  rfl

open Classical in
private theorem residualForcedDifferenceBound_snd {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' μ).2 =
      if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        B0c μ + residualCompositionLinear S F β
          (fun ν => if ν < μ then
            (residualForcedDifferenceBound S F J cauchy B0 B0c β βc β' ν).1 else 0) μ
      else 0 := by
  rw [residualForcedDifferenceBound, WellFounded.fix_eq]
  rfl


/-! ## Analyticity of the coordinate insertions and the closed-ball extension of bounds -/

private def stateInsCLM {n : ℕ} :
    ℂ →L[ℂ] ((ℂ × ℂ × ComplexSpace n) × ℂ) :=
  ContinuousLinearMap.prod (0 : ℂ →L[ℂ] (ℂ × ℂ × ComplexSpace n)) (ContinuousLinearMap.id ℂ ℂ)

private theorem differentiableAt_stateIns {n : ℕ}
    {g : ((ℂ × ℂ × ComplexSpace n) × ℂ) → ℂ} {σ : ℂ} {a : ComplexSpace n} {z u : ℂ}
    (hg : DifferentiableAt ℂ g ((z, σ, a), u)) :
    DifferentiableAt ℂ (fun v => g ((z, σ, a), v)) u := by
  have h1 : HasFDerivAt (fun v => stateInsCLM v + ((z, σ, a), (0 : ℂ))) stateInsCLM u :=
    stateInsCLM.hasFDerivAt.add_const _
  have h2 : (fun v => stateInsCLM v + ((z, σ, a), (0 : ℂ))) = fun v => ((z, σ, a), v) := by
    funext v
    simp [stateInsCLM]
  rw [h2] at h1
  exact hg.comp u h1.differentiableAt

private theorem analyticAt_stateIns {n : ℕ}
    {g : ((ℂ × ℂ × ComplexSpace n) × ℂ) → ℂ} {σ : ℂ} {a : ComplexSpace n} {z u : ℂ}
    (hg : AnalyticAt ℂ g ((z, σ, a), u)) :
    AnalyticAt ℂ (fun v => g ((z, σ, a), v)) u := by
  have hins : AnalyticAt ℂ (fun v => ((z, σ, a), v)) u := by
    have h1 : (fun v => stateInsCLM v + ((z, σ, a), (0 : ℂ))) = fun v => ((z, σ, a), v) := by
      funext v
      have h2v : stateInsCLM v = ((0 : ℂ × ℂ × ComplexSpace n), v) := by
        simp [stateInsCLM]
      rw [h2v]
      simp
    rw [← h1]
    exact (stateInsCLM.analyticAt u).add analyticAt_const
  exact AnalyticAt.comp (f := fun v => ((z, σ, a), v)) hg hins

private theorem continuous_stateIns {n : ℕ} (x : ℂ × ℂ × ComplexSpace n) :
    Continuous (fun v : ℂ => ((x, v) : (ℂ × ℂ × ComplexSpace n) × ℂ)) := by
  have h1 : (fun v => stateInsCLM v + (x, (0 : ℂ))) = fun v => (x, v) := by
    funext v
    have h2v : stateInsCLM v = ((0 : ℂ × ℂ × ComplexSpace n), v) := by
      simp [stateInsCLM]
    rw [h2v]
    simp
  rw [← h1]
  exact stateInsCLM.continuous.add continuous_const

private theorem differentiableAt_stateIns2 {n : ℕ}
    (x : ℂ × ℂ × ComplexSpace n) (v : ℂ) :
    DifferentiableAt ℂ (fun t => (x, t)) v := by
  have h1 : HasFDerivAt (fun t => stateInsCLM t + (x, (0 : ℂ))) stateInsCLM v :=
    stateInsCLM.hasFDerivAt.add_const _
  have h2 : (fun t => stateInsCLM t + (x, (0 : ℂ))) = fun t => (x, t) := by
    funext t
    have h2v : stateInsCLM t = ((0 : ℂ × ℂ × ComplexSpace n), t) := by
      simp [stateInsCLM]
    rw [h2v]
    simp
  rw [h2] at h1
  exact h1.differentiableAt

private def lateralInsCLM {n : ℕ} :
    ℂ →L[ℂ] ((ℂ × ℂ × ComplexSpace n) × ℂ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.prod (ContinuousLinearMap.id ℂ ℂ)
        (0 : ℂ →L[ℂ] ComplexSpace n)))
    (0 : ℂ →L[ℂ] ℂ)

private theorem differentiableAt_statePairIns {g : ℂ × ℂ → ℂ} {σ u : ℂ}
    (hg : DifferentiableAt ℂ g (σ, u)) :
    DifferentiableAt ℂ (fun v => g (σ, v)) u := by
  have h1 : HasFDerivAt (fun v : ℂ => (ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ)) v + ((σ, (0 : ℂ))))
      (ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ) (ContinuousLinearMap.id ℂ ℂ)) u :=
    (ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ)).hasFDerivAt.add_const _
  have h2 : (fun v : ℂ => (ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ)) v + ((σ, (0 : ℂ)))) = fun v => (σ, v) := by
    funext v
    simp
  rw [h2] at h1
  exact hg.comp u h1.differentiableAt

private theorem analyticAt_lateralIns {n : ℕ}
    {g : ((ℂ × ℂ × ComplexSpace n) × ℂ) → ℂ} {σ : ℂ} {a : ComplexSpace n} {z u : ℂ}
    (hg : AnalyticAt ℂ g ((z, σ, a), u)) :
    AnalyticAt ℂ (fun w => g ((z, w, a), u)) σ := by
  have hins : AnalyticAt ℂ (fun w => ((z, w, a), u)) σ := by
    have h1 : (fun w => lateralInsCLM w + ((z, (0 : ℂ), a), u)) = fun w => ((z, w, a), u) := by
      funext w
      have h2w : lateralInsCLM w = (((0 : ℂ), (w, (0 : ComplexSpace n))), (0 : ℂ)) := by
        simp [lateralInsCLM]
      rw [h2w]
      simp
    rw [← h1]
    exact (lateralInsCLM.analyticAt σ).add analyticAt_const
  exact AnalyticAt.comp (f := fun w => ((z, w, a), u)) hg hins

private theorem analyticAt_pairIns {g : ℂ × ℂ → ℂ} {σ u : ℂ}
    (hg : AnalyticAt ℂ g (σ, u)) :
    AnalyticAt ℂ (fun w => g (w, u)) σ := by
  have hins : AnalyticAt ℂ (fun w => (w, u)) σ := by
    have h1 : (fun w => (ContinuousLinearMap.id ℂ ℂ w, (0 : ℂ)) + ((0 : ℂ), u)) =
        fun w => (w, u) := by
      funext w
      simp
    rw [← h1]
    exact ((ContinuousLinearMap.prod (ContinuousLinearMap.id ℂ ℂ)
      (0 : ℂ →L[ℂ] ℂ)).analyticAt σ).add analyticAt_const
  exact AnalyticAt.comp (f := fun w => (w, u)) hg hins

/-- The last slow profile is analytic in the lateral variable. -/
private theorem lateralProfile_last_analyticAt (G : AdditiveLateralGeometry)
    (Sl : SlowProfileList) {p : ℕ} (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R)
    (z : ℂ) (a : ComplexSpace (Sl.count + 1 + p)) {w : ℂ}
    (hw : w ∈ G.domain upper q R) :
    AnalyticAt ℂ (fun w' => lateralSlowProfiles G Sl upper q R (z, w', a)
      (Fin.last Sl.count)) w := by
  have hlogw : AnalyticAt ℂ (fun w' : ℂ => G.logarithm upper q R w') w :=
    G.analytic upper q R hq hR w hw
  have hif : AnalyticAt ℂ (fun w' : ℂ =>
      if 0 < additiveSlowWeight Sl (Fin.last Sl.count) then
        G.logarithm upper q R w'
      else G.logarithm upper q R w' - G.logarithm upper q R z) w := by
    split_ifs with hw2
    · exact hlogw
    · exact hlogw.sub analyticAt_const
  have harg : AnalyticAt ℂ (fun w' : ℂ =>
      (additiveSlowWeight Sl (Fin.last Sl.count) : ℂ) *
        (if 0 < additiveSlowWeight Sl (Fin.last Sl.count) then
          G.logarithm upper q R w'
        else G.logarithm upper q R w' - G.logarithm upper q R z)) w :=
    analyticAt_const.mul hif
  have hexp : AnalyticAt ℂ (fun w' : ℂ =>
      Complex.exp ((additiveSlowWeight Sl (Fin.last Sl.count) : ℂ) *
        (if 0 < additiveSlowWeight Sl (Fin.last Sl.count) then
          G.logarithm upper q R w'
        else G.logarithm upper q R w' - G.logarithm upper q R z))) w := by
    change AnalyticAt ℂ (Complex.exp ∘ fun w' : ℂ =>
      (additiveSlowWeight Sl (Fin.last Sl.count) : ℂ) *
        (if 0 < additiveSlowWeight Sl (Fin.last Sl.count) then
          G.logarithm upper q R w'
        else G.logarithm upper q R w' - G.logarithm upper q R z)) w
    exact AnalyticAt.comp analyticAt_cexp harg
  dsimp only [lateralSlowProfiles]
  exact analyticAt_const.mul hexp

/-- A bound on an open ball extends to its closure for functions continuous on a larger ball. -/
private theorem bound_of_closedBall {g : ℂ → ℂ} {A : ℝ} {c : ℂ} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρlt : ρ < ρ')
    (hcont : ContinuousOn g (Metric.ball c ρ'))
    (hball : ∀ v, ‖v - c‖ < ρ → ‖g v‖ ≤ A) {v : ℂ} (hv : ‖v - c‖ ≤ ρ) : ‖g v‖ ≤ A := by
  by_cases hlt : ‖v - c‖ < ρ
  · exact hball v hlt
  · have hveq : ‖v - c‖ = ρ := le_antisymm hv (by linarith)
    set γ : ℝ → ℂ := fun t => c + t • (v - c) with hγ
    have hmaps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (Metric.ball c ρ') := by
      intro t ht
      have hnorm : ‖γ t - c‖ ≤ ρ := by
        have h1 : γ t - c = t • (v - c) := by
          dsimp only [γ]
          rw [add_sub_cancel_left]
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hveq]
        calc t * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right ht.2 hρ.le
          _ = ρ := one_mul ρ
      exact Metric.mem_ball.mpr (by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hnorm hρlt)
    have hcontγ : ContinuousOn (fun t => ‖g (γ t)‖) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.norm ?_
      refine hcont.comp (f := γ) ?_ hmaps
      exact (continuous_const.add
        (continuous_id.smul (continuous_const : Continuous fun _ : ℝ => v - c))).continuousOn
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g (γ t)‖ ≤ A := by
      intro t ht
      refine hball (γ t) ?_
      have h1 : γ t - c = t • (v - c) := by
        dsimp only [γ]
        rw [add_sub_cancel_left]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hveq]
      calc t * ρ < 1 * ρ := mul_lt_mul_of_pos_right ht.2 hρ
        _ = ρ := one_mul ρ
    have hmem : ∀ᶠ t in 𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1, ‖g (γ t)‖ ≤ A := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hio := Set.mem_Ioo.1 ht
      exact hbound t ⟨by linarith, hio.2⟩
    have htendsto : Filter.Tendsto (fun t => ‖g (γ t)‖) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1)
        (𝓝 (‖g (γ 1)‖)) := by
      refine ContinuousWithinAt.tendsto
        (hcontγ.continuousWithinAt (Set.right_mem_Icc.2 zero_le_one)) |>.mono_left ?_
      have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
        intro t ht
        have hio := Set.mem_Ioo.1 ht
        simp only [Set.mem_Icc]
        constructor <;> linarith
      exact nhdsWithin_mono 1 hsub
    have h1cl : (1 : ℝ) ∈ closure (Set.Ioo (1 / 2 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      norm_num
    have hnb : (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp h1cl
    have hfinal := le_of_tendsto htendsto hmem
    have hγ1 : γ 1 = v := by
      dsimp only [γ]
      simp
    rwa [hγ1] at hfinal

set_option maxHeartbeats 1600000 in
/- Proof sketch (pattern of `residual_anchor_difference`, without barrier weights: all scales `1`).
Take `J₀` from `residual_square_kernel K hK`. Write `x σ u := ((z, σ, a), u)`, `t, C` the actual
transformation and drift of anchor `R`, `D μ := t μ - p μ`, `Dc μ := C μ - pc μ`,
`k := residualSideDegree side`, `ψ := residualSquareDepth w₀ P`, `E σ := exp (-(ψ σ / 4))`.
Facts: the points `x σ u` (`σ` in the square, `‖u - center‖ < r`) lie in the parameter domain, so
`T.majorizes` bounds `t, C` by the majorant, `T.drift_equation` and `T.transform_equation` hold, and
`‖additiveBFieldTaylor … α‖ ≤ residualFieldMajorant S α` (`norm_additiveBFieldTaylor_le` with
`T.profile_room`, `r ≤ T.stateRadius < S.stateRadius / 8`, `T.parameterRadius_small`; pure increments
by `additiveBFieldTaylor_pure_increment`). `t 0 = 0` (`transform_balanced`), `p 0 = 0`.
Strong induction on `μ ∈ B` (well-founded `<`, `B` down-closed), for both kinds and all `σ`, `u` in the
reservoir of `k μ`, of `‖D μ‖ ≤ (b₁ μ).1 E σ + (b₂ μ).1` and `‖Dc μ‖ ≤ (b₁ μ).2 E σ + (b₂ μ).2`:
* balanced of positive charge: `Dc μ = (Comp t - Comp p) - (pc μ - Comp p)`;
  `norm_additiveBCompositionCoefficient_sub_le` (`s := 1`, `β := majorant + βp`, `δ := b₁.1 E + b₂.1`
  at `ν < μ`, reservoirs of smaller side degree contain that of `μ`) and linearity of
  `residualCompositionLinear` in `δ` split the bound into the two parts; the defect `≤ Mres μ` goes
  to the constant part (`B0c`);
* balanced transformation and other drifts: both sides vanish (`transform_balanced`, `drift_support`
  and the support hypotheses of `p`, `pc`);
* imbalanced: `e σ := D μ (x σ u)` is analytic near the square (`T.transform_analytic`, the
  analyticity of `p`); with `F σ := deriv e σ + (Δ (1 + Z σ) + κ / σ) e σ` (continuous) the two
  derivative identities give `F = (Comp t - Comp p) - (Drift (t, C) - Drift (p, pc)) - ρ σ`;
  bound the composition part as above and the drift part by `norm_additiveBDriftProduct_sub_le`
  (`L := 2^(k μ + 2) / r`: Cauchy for `∂_u D ν` from the reservoir of `k μ - 1`, used only where the
  drift factor `C ν'` is nonzero, i.e. balanced of positive charge, so `k ν < k μ`; `β'` bounds
  `∂_u p`); so `‖F σ‖ ≤ M E σ + M'` with `M, M'` the brackets of `b₁, b₂`. Start values at the chord
  starts (square points): `‖D μ‖ ≤ majorant + βp = B0 μ`. `residual_square_kernel` with
  `Z σ := lateralSlowProfiles … (z, σ, a) (last)` (`‖Z‖ < 1/4` by `T.profile_room`) concludes. -/
/-- On a square of half-side `P ≤ ‖w₀‖ / 4` inside the parameter domain, with `‖w₀‖ ≥ 16 K`, the
differences between the actual coefficients and a comparison family that solves the transport and
drift equations up to defects `Mres` are bounded, at every index of a down-closed block with power
ratio `K`, by a part decaying from the vertical sides (start values: the majorants of both
families) and a constant part (the defects), both given by the forced recursive difference bound,
on the state reservoir of the index's side degree. Source: `06-additive.tex:562–664`. -/
theorem residual_square_difference {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ J₀ : ℝ, 0 < J₀ ∧
      ∀ (side : Bool) (B : Set (AdditiveFastIndex S)),
      (∀ μ ν, ν ≤ μ → μ ∈ B → ν ∈ B) →
      (∀ μ ∈ B, additiveImbalance S μ ≠ 0 →
        |(additiveFastPower S μ : ℝ)| ≤ K * |(additiveImbalance S μ : ℝ)|) →
      ∀ (upper : Bool) (q R : ℝ), T.geometry.threshold < q → 4 * q < R →
      ∀ (z w₀ : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (P r : ℝ),
      0 < P → 4 * P ≤ ‖w₀‖ → 16 * K ≤ ‖w₀‖ → 0 < r → r ≤ T.stateRadius →
      (∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < r →
        ((z, σ, a), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q R) →
      ∀ (p pc : AdditiveResidualCoefficients S) (βp β' Mres : AdditiveFastIndex S → ℝ),
      (∀ ν, 0 ≤ βp ν) → (∀ ν, 0 ≤ β' ν) → (∀ ν, 0 ≤ Mres ν) →
      (∀ μ, ∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < r →
        AnalyticAt ℂ (fun y : ℂ × ℂ => p μ ((z, y.1, a), y.2)) (σ, u) ∧
        AnalyticAt ℂ (fun y : ℂ × ℂ => pc μ ((z, y.1, a), y.2)) (σ, u)) →
      (∀ μ, ∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < r →
        (additiveImbalance S μ = 0 → p μ ((z, σ, a), u) = 0) ∧
        (additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 → pc μ ((z, σ, a), u) = 0)) →
      (∀ μ ∈ B, ∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < r →
        ‖p μ ((z, σ, a), u)‖ ≤ βp μ ∧ ‖pc μ ((z, σ, a), u)‖ ≤ βp μ ∧
        ‖deriv (fun v => p μ ((z, σ, a), v)) u‖ ≤ β' μ) →
      (∀ μ ∈ B, additiveImbalance S μ ≠ 0 → ∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ,
        ‖u - (S.stateCenter : ℂ)‖ < r → ∃ ρ : ℂ, ‖ρ‖ ≤ Mres μ ∧
        HasDerivAt (fun w' => p μ ((z, w', a), u))
          (additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, σ, a), u) -
            additiveBDriftProduct S p pc μ ((z, σ, a), u) -
            ((additiveImbalance S μ : ℂ) *
                (1 + lateralSlowProfiles T.geometry S.slow upper q R (z, σ, a)
                  (Fin.last S.slow.count)) +
              (additiveFastPower S μ : ℂ) / σ) * p μ ((z, σ, a), u) + ρ) σ) →
      (∀ μ ∈ B, additiveImbalance S μ = 0 → 0 < additiveLeftCharge S μ →
        ∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < r →
        ‖pc μ ((z, σ, a), u) -
          additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, σ, a), u)‖ ≤ Mres μ) →
      ∀ μ ∈ B, ∀ σ ∈ residualSquare w₀ P, ∀ u : ℂ,
        ‖u - (S.stateCenter : ℂ)‖ < residualStateReservoir r (residualSideDegree side μ) →
        ∀ kind : Bool,
          ‖residualCoefficientOf T kind upper q R μ ((z, σ, a), u) -
              (if kind then p else pc) μ ((z, σ, a), u)‖ ≤
            (if kind then
                (residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
                  (fun ν => 2 ^ (residualSideDegree side ν + 2) / r)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν) (fun _ => 0)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν) β' μ).1
              else
                (residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
                  (fun ν => 2 ^ (residualSideDegree side ν + 2) / r)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν) (fun _ => 0)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν) β' μ).2) *
              Real.exp (-(residualSquareDepth w₀ P σ / 4)) +
            (if kind then
                (residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
                  (fun ν => 2 ^ (residualSideDegree side ν + 2) / r) Mres Mres
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν) β' μ).1
              else
                (residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀)
                  (fun ν => 2 ^ (residualSideDegree side ν + 2) / r) Mres Mres
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν)
                  (fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν) β' μ).2) := by
  classical
  obtain ⟨J₀, hJ₀pos, hkernel⟩ := residual_square_kernel K hK
  refine ⟨J₀, hJ₀pos, ?_⟩
  intro side B hBdown hBpower upper q R hq hR z w₀ a P r hP hPw hwK hr hrT hdomain p pc βp β' Mres
    hβp hβ' hMres hanalyt hsupport hbound hderiv hdefect
  set cSt : ℂ := (S.stateCenter : ℂ) with hcSt
  set k : AdditiveFastIndex S → ℕ := residualSideDegree side with hk
  set Maj : AdditiveFastIndex S → ℝ :=
    fun ν => T.majorant (residualLeftPart ν) (residualRightPart ν) + βp ν with hMaj
  set cau : AdditiveFastIndex S → ℝ := fun ν => 2 ^ (k ν + 2) / r with hcau
  set b₁ : AdditiveFastIndex S → ℝ × ℝ :=
    residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀) cau Maj
      (fun _ => 0) Maj Maj β' with hb₁
  set b₂ : AdditiveFastIndex S → ℝ × ℝ :=
    residualForcedDifferenceBound S (residualFieldMajorant S) (fun _ => J₀) cau Mres Mres
      Maj Maj β' with hb₂
  -- reservoir facts
  have hres_pos : ∀ j : ℕ, 0 < residualStateReservoir r j := by
    intro j; dsimp [residualStateReservoir]; positivity
  have hres_le : ∀ j : ℕ, residualStateReservoir r j ≤ r / 2 := by
    intro j
    have h1 : (1 + (1 / 2 : ℝ) ^ j) ≤ 2 := by
      have hp : (1 / 2 : ℝ) ^ j ≤ 1 := by
        have hp' := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.zero_le j)
        rwa [pow_zero] at hp'
      linarith
    dsimp [residualStateReservoir]
    calc r / 4 * (1 + (1 / 2 : ℝ) ^ j) ≤ r / 4 * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r / 2 := by ring
  have hres_lt : ∀ j : ℕ, residualStateReservoir r j < r :=
    fun j => lt_of_le_of_lt (hres_le j) (by linarith)
  have hres_mono : ∀ j j' : ℕ, j ≤ j' →
      residualStateReservoir r j' ≤ residualStateReservoir r j := by
    intro j j' hj
    dsimp [residualStateReservoir]
    have hp : (1 / 2 : ℝ) ^ j' ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hj
    have hadd : (1 + (1 / 2 : ℝ) ^ j') ≤ (1 + (1 / 2 : ℝ) ^ j) := by linarith
    exact mul_le_mul_of_nonneg_left hadd (by positivity)
  have hres_gap : ∀ j : ℕ, (2 : ℝ) ^ (j + 3) / r *
      (residualStateReservoir r j - residualStateReservoir r (j + 1)) = 1 := by
    intro j
    have h1 : residualStateReservoir r j - residualStateReservoir r (j + 1) =
        r / 4 * (1 / (2 : ℝ) ^ (j + 1)) := by
      dsimp [residualStateReservoir]
      have hpow : (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]; ring
      have hp : (1 / 2 : ℝ) ^ (j + 1) = 1 / (2 : ℝ) ^ (j + 1) := by
        rw [div_pow]; norm_num
      calc r / 4 * (1 + (1 / 2 : ℝ) ^ j) - r / 4 * (1 + (1 / 2 : ℝ) ^ (j + 1))
          = r / 4 * ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ (j + 1)) := by ring
        _ = r / 4 * (1 / (2 : ℝ) ^ (j + 1)) := by rw [hpow, hp]
    rw [h1]
    have hpe : (2 : ℝ) ^ (j + 3) = (2 : ℝ) ^ (j + 1) * 4 := by
      rw [show j + 3 = j + 1 + 2 by omega, pow_add, pow_two]; ring
    rw [hpe]
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hp2 : (2 : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  -- side degree facts
  have hk_mono : ∀ ν μ : AdditiveFastIndex S, ν ≤ μ → k ν ≤ k μ := by
    intro ν μ h
    rw [hk]
    dsimp only [residualSideDegree]
    split_ifs with hs
    · exact Finset.sum_le_sum fun i _ => h _
    · exact Finset.sum_le_sum fun j _ => h _
  have hk_add : ∀ ν ν' : AdditiveFastIndex S, k (ν + ν') = k ν + k ν' := by
    intro ν ν'
    rw [hk]
    dsimp only [residualSideDegree]
    split_ifs with hs
    · simp only [residualLeftPart, Pi.add_apply, Finset.sum_add_distrib]
    · simp only [residualRightPart, Pi.add_apply, Finset.sum_add_distrib]
  have hleft_sum_pos : ∀ ν : AdditiveFastIndex S, 0 < additiveLeftCharge S ν →
      0 < ∑ i, residualLeftPart ν i := by
    intro ν hν
    by_contra hle
    have hzero : ∀ i, residualLeftPart ν i = 0 := by
      intro i
      have h1 : residualLeftPart ν i ≤ ∑ i', residualLeftPart ν i' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ∑ i', residualLeftPart ν i' = 0 := Nat.eq_zero_of_not_pos hle
      omega
    apply hν.ne'
    dsimp only [additiveLeftCharge, residualLeftPart]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz := hzero i
    dsimp only [residualLeftPart] at hz
    rw [hz, mul_zero]
  have hright_sum_pos : ∀ ν : AdditiveFastIndex S, 0 < additiveRightCharge S ν →
      0 < ∑ j, residualRightPart ν j := by
    intro ν hν
    by_contra hle
    have hzero : ∀ j, residualRightPart ν j = 0 := by
      intro j
      have h1 : residualRightPart ν j ≤ ∑ j', residualRightPart ν j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : ∑ j', residualRightPart ν j' = 0 := Nat.eq_zero_of_not_pos hle
      omega
    apply hν.ne'
    dsimp only [additiveRightCharge, residualRightPart]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz := hzero j
    dsimp only [residualRightPart] at hz
    rw [hz, mul_zero]
  have hk_pos_of_drift : ∀ ν : AdditiveFastIndex S, 0 < additiveLeftCharge S ν →
      additiveLeftCharge S ν = additiveRightCharge S ν → 0 < k ν := by
    intro ν hleft heq
    cases side with
    | true => exact hleft_sum_pos ν hleft
    | false =>
      have hright : 0 < additiveRightCharge S ν := by rw [← heq]; exact hleft
      exact hright_sum_pos ν hright
  -- majorant facts
  have hMajnneg : ∀ ν : AdditiveFastIndex S, 0 ≤ Maj ν := fun ν =>
    add_nonneg (T.majorant_nonnegative _ _) (hβp ν)
  have hparts : ∀ ν : AdditiveFastIndex S,
      Fin.append (residualLeftPart ν) (residualRightPart ν) = ν := by
    intro ν
    ext j
    refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  have htmaj : ∀ ν : AdditiveFastIndex S, ∀ σ ∈ residualSquare w₀ P, ∀ v : ℂ, ‖v - cSt‖ < r →
      ‖T.transformCoefficient upper q R ν ((z, σ, a), v)‖ +
        ‖T.driftCoefficient upper q R ν ((z, σ, a), v)‖ ≤
      T.majorant (residualLeftPart ν) (residualRightPart ν) := by
    intro ν σ hσ v hv
    have hx := T.majorizes upper q R (residualLeftPart ν) (residualRightPart ν)
      ((z, σ, a), v) hq hR (hdomain σ hσ v hv)
    rw [hparts ν] at hx
    exact hx
  have hprof : ∀ σ ∈ residualSquare w₀ P, ∀ v : ℂ, ‖v - cSt‖ < r →
      ‖lateralSlowProfiles T.geometry S.slow upper q R (z, σ, a)‖ < min S.profileRadius (1 / 4) :=
    fun σ hσ v hv => T.profile_room upper q R ((z, σ, a), v) hq hR (hdomain σ hσ v hv)
  have hTaylor : ∀ σ ∈ residualSquare w₀ P, ∀ v : ℂ, ‖v - cSt‖ < r →
      ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ,
      ‖additiveBFieldTaylor T.geometry S upper q R ((z, σ, a), v) α‖ ≤
        residualFieldMajorant S α := by
    intro σ hσ v hv α
    by_cases hpure : ∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0
    · have h0 : additiveBFieldTaylor T.geometry S upper q R ((z, σ, a), v) α = 0 :=
        additiveBFieldTaylor_pure_increment S T.geometry T.profileRadius T.parameterRadius
          T.stateRadius upper q R hq hR T.profile_room
          (le_of_lt T.parameterRadius_small)
          (le_of_lt (T.stateRadius_small.trans_le (by linarith [S.stateRadius_positive])))
          ((z, σ, a), v) (hdomain σ hσ v hv) α (fun i => hpure i)
      rw [h0, norm_zero]
      exact residualFieldMajorant_nonneg S α
    · rw [not_forall] at hpure
      obtain ⟨i, hi⟩ := hpure
      have hu : ‖v - cSt‖ < S.stateRadius / 2 := by
        have h4 : S.stateRadius / 8 ≤ S.stateRadius / 2 := by
          have := S.stateRadius_positive
          linarith
        calc ‖v - cSt‖ < r := hv
          _ ≤ T.stateRadius := hrT
          _ < S.stateRadius / 8 := T.stateRadius_small
          _ ≤ S.stateRadius / 2 := h4
      have hbox := hdomain σ hσ v hv
      simp only [additiveBParameterDomain, Set.mem_setOf_eq] at hbox
      obtain ⟨_, _, hbox', _⟩ := hbox
      simp only [radialProfileBox, Set.mem_setOf_eq] at hbox'
      obtain ⟨_, hη⟩ := hbox'
      exact norm_additiveBFieldTaylor_le T.geometry S upper q R ((z, σ, a), v)
        (lt_of_lt_of_le (hprof σ hσ v hv) (min_le_left _ _)) hu
        (lt_trans hη T.parameterRadius_small) α ⟨i, hi⟩
  have hσne : ∀ σ ∈ residualSquare w₀ P, σ ≠ 0 := by
    intro σ hσ h0
    obtain ⟨hre, him⟩ := hσ
    have hnormle : ‖σ - w₀‖ ≤ Real.sqrt 2 * P := by
      have hsq : ‖σ - w₀‖ ^ 2 ≤ (Real.sqrt 2 * P) ^ 2 := by
        have hsq' : ‖σ - w₀‖ ^ 2 = (σ - w₀).re ^ 2 + (σ - w₀).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        rw [hsq', show (Real.sqrt 2 * P) ^ 2 = 2 * P ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
        have e1 : (σ - w₀).re ^ 2 ≤ P ^ 2 := by
          have hm := mul_le_mul hre hre (abs_nonneg _) hP.le
          calc (σ - w₀).re ^ 2 = |(σ - w₀).re| * |(σ - w₀).re| := by
                rw [← sq_abs (σ - w₀).re, sq]
            _ ≤ P * P := hm
            _ = P ^ 2 := (sq P).symm
        have e2 : (σ - w₀).im ^ 2 ≤ P ^ 2 := by
          have hm := mul_le_mul him him (abs_nonneg _) hP.le
          calc (σ - w₀).im ^ 2 = |(σ - w₀).im| * |(σ - w₀).im| := by
                rw [← sq_abs (σ - w₀).im, sq]
            _ ≤ P * P := hm
            _ = P ^ 2 := (sq P).symm
        nlinarith [sq_nonneg P, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hs2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (Real.sqrt 2)]
    have hw : ‖w₀‖ ≤ ‖σ‖ + ‖σ - w₀‖ := by
      have h1 : σ + (w₀ - σ) = w₀ := by ring
      calc ‖w₀‖ = ‖σ + (w₀ - σ)‖ := by rw [h1]
        _ ≤ ‖σ‖ + ‖w₀ - σ‖ := norm_add_le σ (w₀ - σ)
        _ = ‖σ‖ + ‖σ - w₀‖ := by rw [norm_sub_rev]
    have hw0 : 0 < ‖w₀‖ := by nlinarith [hP, hPw]
    have h1 : Real.sqrt 2 * P ≤ ‖w₀‖ / 2 := by
      have h2 : Real.sqrt 2 * P ≤ 2 * P := mul_le_mul_of_nonneg_right hs2 hP.le
      have h3 : 2 * P ≤ ‖w₀‖ / 2 := by linarith
      exact le_trans h2 h3
    have h3 : ‖w₀‖ / 2 ≤ ‖σ‖ := by
      have h4 : ‖w₀‖ ≤ ‖σ‖ + Real.sqrt 2 * P :=
        le_trans hw (add_le_add_right hnormle ‖σ‖)
      nlinarith [h1]
    rw [h0] at h3
    simp at h3
    linarith
  have himbal0 : additiveImbalance S 0 = 0 := by
    simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]
  -- the main induction
  have main : ∀ μ : AdditiveFastIndex S, μ ∈ B → ∀ σ ∈ residualSquare w₀ P, ∀ v : ℂ,
      ‖v - cSt‖ < residualStateReservoir r (k μ) →
      ‖T.transformCoefficient upper q R μ ((z, σ, a), v) - p μ ((z, σ, a), v)‖ ≤
        (b₁ μ).1 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ μ).1 ∧
      ‖T.driftCoefficient upper q R μ ((z, σ, a), v) - pc μ ((z, σ, a), v)‖ ≤
        (b₁ μ).2 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ μ).2 := by
    intro μ
    induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
    | h μ ih =>
    intro hμ σ hσ u hu
    have hur : ‖u - cSt‖ < r := lt_trans hu (hres_lt (k μ))
    have hxdom := hdomain σ hσ u hur
    have hμdown : ∀ ν : AdditiveFastIndex S, ν < μ → ν ∈ B := fun ν hν =>
      hBdown μ ν hν.le hμ
    have IH : ∀ ν : AdditiveFastIndex S, ν < μ → ∀ σ' ∈ residualSquare w₀ P, ∀ v : ℂ,
        ‖v - cSt‖ < residualStateReservoir r (k ν) →
        ‖T.transformCoefficient upper q R ν ((z, σ', a), v) - p ν ((z, σ', a), v)‖ ≤
          (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P σ' / 4)) + (b₂ ν).1 ∧
        ‖T.driftCoefficient upper q R ν ((z, σ', a), v) - pc ν ((z, σ', a), v)‖ ≤
          (b₁ ν).2 * Real.exp (-(residualSquareDepth w₀ P σ' / 4)) + (b₂ ν).2 :=
      fun ν hν σ' hσ' v hv => ih ν hν (hμdown ν hν) σ' hσ' v hv
    have hkμν : ∀ ν : AdditiveFastIndex S, ν < μ →
        residualStateReservoir r (k μ) ≤ residualStateReservoir r (k ν) := fun ν hν =>
      hres_mono (k ν) (k μ) (hk_mono ν μ hν.le)
    have hIHu : ∀ ν : AdditiveFastIndex S, ν < μ →
        ‖T.transformCoefficient upper q R ν ((z, σ, a), u) - p ν ((z, σ, a), u)‖ ≤
          (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ ν).1 ∧
        ‖T.driftCoefficient upper q R ν ((z, σ, a), u) - pc ν ((z, σ, a), u)‖ ≤
          (b₁ ν).2 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ ν).2 :=
      fun ν hν => IH ν hν σ hσ u (lt_of_lt_of_le hu (hkμν ν hν))
    -- bounds of both families at the current point and below
    have htMaj : ∀ ν : AdditiveFastIndex S, ν ≤ μ →
        ‖T.transformCoefficient upper q R ν ((z, σ, a), u)‖ ≤ Maj ν := by
      intro ν hν
      have hsum := htmaj ν σ hσ u hur
      exact le_trans (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hsum)
        (le_add_of_nonneg_right (hβp ν))
    have hCMaj : ∀ ν : AdditiveFastIndex S, ν ≤ μ →
        ‖T.driftCoefficient upper q R ν ((z, σ, a), u)‖ ≤ Maj ν := by
      intro ν hν
      have hsum := htmaj ν σ hσ u hur
      exact le_trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hsum)
        (le_add_of_nonneg_right (hβp ν))
    have hbnn : ∀ ν : AdditiveFastIndex S, 0 ≤ (b₁ ν).1 ∧ 0 ≤ (b₁ ν).2 ∧
        0 ≤ (b₂ ν).1 ∧ 0 ≤ (b₂ ν).2 := by
      intro ν
      have hcanneg : ∀ ν : AdditiveFastIndex S, 0 ≤ cau ν := by
        intro ν
        dsimp only [hcau, cau]
        exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hr.le
      have e1 := residualForcedDifferenceBound_nonneg (residualFieldMajorant S)
        (fun α => residualFieldMajorant_nonneg S α) (fun _ => J₀) cau Maj (fun _ => 0)
        Maj Maj β' (fun _ => hJ₀pos.le) hcanneg (fun _ => hMajnneg _)
        (fun _ => le_rfl) (fun _ => hMajnneg _) (fun _ => hMajnneg _) (fun _ => hβ' _) ν
      have e2 := residualForcedDifferenceBound_nonneg (residualFieldMajorant S)
        (fun α => residualFieldMajorant_nonneg S α) (fun _ => J₀) cau Mres Mres
        Maj Maj β' (fun _ => hJ₀pos.le) hcanneg (fun _ => hMres _)
        (fun _ => hMres _) (fun _ => hMajnneg _) (fun _ => hMajnneg _) (fun _ => hβ' _) ν
      exact ⟨e1.1, e1.2, e2.1, e2.2⟩
    -- the composition-difference bound, at every point of the square
    have hcomp : ∀ w ∈ residualSquare w₀ P,
        ‖additiveBCompositionCoefficient T.geometry S upper q R
            (T.transformCoefficient upper q R) μ ((z, w, a), u) -
          additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, w, a), u)‖ ≤
          Real.exp (-(residualSquareDepth w₀ P w / 4)) *
            residualCompositionLinear S (residualFieldMajorant S) Maj
              (fun ν => if ν < μ then (b₁ ν).1 else 0) μ +
            residualCompositionLinear S (residualFieldMajorant S) Maj
              (fun ν => if ν < μ then (b₂ ν).1 else 0) μ := by
      intro w hw
      have hprodμ : ∏ j, (fun _ => (1 : ℝ)) j ^ μ j = 1 :=
        Finset.prod_eq_one fun j _ => one_pow _
      have hprodν : ∀ ν : AdditiveFastIndex S, ∏ j, (fun _ => (1 : ℝ)) j ^ ν j = 1 :=
        fun ν => Finset.prod_eq_one fun j _ => one_pow _
      have hprodα : ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ,
          ∏ j, ((fun _ => (1 : ℝ)) j)⁻¹ ^ α (Fin.castSucc j) = 1 :=
        fun α => Finset.prod_eq_one fun j _ => by rw [inv_one, one_pow]
      have hb := norm_additiveBCompositionCoefficient_sub_le T.geometry S upper q R
        (T.transformCoefficient upper q R) p μ ((z, w, a), u) (fun _ => (1 : ℝ))
        (fun j => by norm_num) (residualFieldMajorant S)
        (fun α => residualFieldMajorant_nonneg S α)
        (fun α hα => by
          dsimp only [residualFieldMajorant]
          rw [if_pos (show ∀ i : Fin (S.left.count + S.right.count),
            α (Fin.castAdd 1 i) = 0 from hα)])
        (fun α => by
          rw [hprodα α, mul_one]
          exact hTaylor w hw u hur α)
        Maj (fun ν =>
          (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1)
        (fun _ => hMajnneg _)
        (fun ν =>
          add_nonneg (mul_nonneg (hbnn ν).1 (Real.exp_nonneg _)) (hbnn ν).2.2.1)
        (T.transform_constant_zero upper q R ((z, w, a), u))
        ((hsupport 0 w hw u hur).1 himbal0)
        (fun ν hν => by
          rw [hprodν ν, mul_one]
          exact le_trans (le_trans (le_add_of_nonneg_right (norm_nonneg _))
            (htmaj ν w hw u hur)) (le_add_of_nonneg_right (hβp ν)))
        (fun ν hν => by
          rw [hprodν ν, mul_one]
          linarith [(hbound ν (hμdown ν hν) w hw u hur).1,
            T.majorant_nonnegative (residualLeftPart ν) (residualRightPart ν), hβp ν])
        (fun ν hν => by
          rw [hprodν ν, mul_one]
          exact (IH ν hν w hw u (lt_of_lt_of_le hu (hkμν ν hν))).1)
      rw [hprodμ, one_mul] at hb
      have hsplit : (fun ν => if ν < μ then
            (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 else 0) =
          fun ν => Real.exp (-(residualSquareDepth w₀ P w / 4)) *
              (fun ν => if ν < μ then (b₁ ν).1 else 0) ν +
            (fun ν => if ν < μ then (b₂ ν).1 else 0) ν := by
        funext ν
        dsimp only
        split_ifs with hν <;> ring
      rw [hsplit, residualCompositionLinear_const_mul_add] at hb
      have hβle : ∀ ν : AdditiveFastIndex S, (if ν < μ then Maj ν else 0) ≤ Maj ν := by
        intro ν
        split_ifs with hν
        · exact le_rfl
        · exact hMajnneg ν
      have hβupnn : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then Maj ν else 0) := by
        intro ν
        split_ifs with hν
        · exact hMajnneg ν
        · exact le_rfl
      have hδ₁nn : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then (b₁ ν).1 else 0) := by
        intro ν
        split_ifs with hν
        · exact (hbnn ν).1
        · exact le_rfl
      have hδ₂nn : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then (b₂ ν).1 else 0) := by
        intro ν
        split_ifs with hν
        · exact (hbnn ν).2.2.1
        · exact le_rfl
      refine hb.trans (add_le_add (mul_le_mul_of_nonneg_left
        (c := residualCompositionLinear S (residualFieldMajorant S) Maj
          (fun ν => if ν < μ then (b₁ ν).1 else 0) μ)
        (residualCompositionLinear_le (residualFieldMajorant S)
          (fun α => residualFieldMajorant_nonneg S α)
          (fun ν => if ν < μ then Maj ν else 0) Maj
          (fun ν => if ν < μ then (b₁ ν).1 else 0) hβle hβupnn hMajnneg hδ₁nn μ)
        (Real.exp_nonneg _))
        (residualCompositionLinear_le (residualFieldMajorant S)
          (fun α => residualFieldMajorant_nonneg S α)
          (fun ν => if ν < μ then Maj ν else 0) Maj
          (fun ν => if ν < μ then (b₂ ν).1 else 0) hβle hβupnn hMajnneg hδ₂nn μ))
    by_cases himbal : additiveImbalance S μ ≠ 0
    · -- the imbalanced index: transport kernel on the square
      have hcaunn : 0 ≤ cau μ := by
        rw [hcau]
        exact div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hr.le
      have hδ₁nnup : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then (b₁ ν).1 else 0) := by
        intro ν
        split_ifs with hν
        · exact (hbnn ν).1
        · exact le_rfl
      have hδ₂nnup : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then (b₂ ν).1 else 0) := by
        intro ν
        split_ifs with hν
        · exact (hbnn ν).2.2.1
        · exact le_rfl
      have hδ₁cnup : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then (b₁ ν).2 else 0) := by
        intro ν
        split_ifs with hν
        · exact (hbnn ν).2.1
        · exact le_rfl
      have hδ₂cnup : ∀ ν : AdditiveFastIndex S, 0 ≤ (if ν < μ then (b₂ ν).2 else 0) := by
        intro ν
        split_ifs with hν
        · exact (hbnn ν).2.2.2
        · exact le_rfl
      -- the Cauchy estimate for the state derivatives of the lower differences
      have hderivCauchy : ∀ (w : ℂ) (hw : w ∈ residualSquare w₀ P) (ν : AdditiveFastIndex S),
          k ν + 1 ≤ k μ → ν < μ →
          ‖deriv (fun v => T.transformCoefficient upper q R ν ((z, w, a), v) -
            p ν ((z, w, a), v)) u‖ ≤
            cau μ * ((b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1) := by
        intro w hw ν hkν hνlt
        obtain ⟨j, hj⟩ : ∃ j, k μ = j + 1 := ⟨k μ - 1, by omega⟩
        have hurj : ‖u - cSt‖ < residualStateReservoir r (j + 1) := by rw [← hj]; exact hu
        have hgAt : ∀ v ∈ Metric.ball cSt r,
            ContinuousAt (fun w' => T.transformCoefficient upper q R ν ((z, w, a), w') -
              p ν ((z, w, a), w')) v := by
          intro v hv
          rw [Metric.mem_ball, dist_eq_norm] at hv
          have h1 : ContinuousAt (T.transformCoefficient upper q R ν) ((z, w, a), v) :=
            (T.transform_analytic upper q R ν hq hR ((z, w, a), v)
              (hdomain w hw v hv)).differentiableAt.continuousAt
          have h2 : ContinuousAt (fun y : ℂ × ℂ => p ν ((z, y.1, a), y.2)) (w, v) :=
            ((hanalyt ν w hw v hv).1).differentiableAt.continuousAt
          exact (h1.comp (continuous_stateIns (z, w, a)).continuousAt).sub
            (h2.comp (Continuous.prodMk_right w).continuousAt)
        have hAj : ∀ v, ‖v - cSt‖ ≤ residualStateReservoir r j →
            ‖T.transformCoefficient upper q R ν ((z, w, a), v) - p ν ((z, w, a), v)‖ ≤
              (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 := by
          intro v hv
          have hkνj : k ν ≤ j := by omega
          refine bound_of_closedBall (g := fun v => T.transformCoefficient upper q R ν
              ((z, w, a), v) - p ν ((z, w, a), v)) (ρ' := r)
            (hres_pos j) ?_ ?_ ?_ hv
          · exact lt_of_le_of_lt (hres_le j) (by linarith)
          · intro v hv'
            exact (hgAt v hv').continuousWithinAt
          · intro v hv'
            exact (IH ν hνlt w hw v (lt_of_lt_of_le hv' (hres_mono (k ν) j hkνj))).1
        set Rv : ℝ := residualStateReservoir r j - ‖u - cSt‖ with hRv
        have hRvpos : 0 < Rv := by
          have h2 : residualStateReservoir r (j + 1) < residualStateReservoir r j := by
            have h3 : (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ j := by
              have hp : 0 < (1 / 2 : ℝ) ^ j := pow_pos (by norm_num) j
              rw [pow_succ]
              calc (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ j * 1 :=
                  mul_lt_mul_of_pos_left (by norm_num) hp
                _ = (1 / 2 : ℝ) ^ j := by rw [mul_one]
            have h4 : r / 4 * (1 / 2 : ℝ) ^ (j + 1) < r / 4 * (1 / 2 : ℝ) ^ j :=
              mul_lt_mul_of_pos_left h3 (by positivity)
            rw [show residualStateReservoir r (j + 1)
                  = r / 4 + r / 4 * (1 / 2 : ℝ) ^ (j + 1) from by
                  dsimp only [residualStateReservoir]; ring,
              show residualStateReservoir r j = r / 4 + r / 4 * (1 / 2 : ℝ) ^ j from by
                dsimp only [residualStateReservoir]; ring]
            linarith
          rw [hRv]
          linarith
        have hballsub : Metric.ball u Rv ⊆ Metric.ball cSt (residualStateReservoir r j) := by
          intro y hy
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          have htri : ‖y - cSt‖ ≤ ‖y - u‖ + ‖u - cSt‖ := by
            have h5 : y - cSt = (y - u) + (u - cSt) := by ring
            rw [h5]
            exact norm_add_le _ _
          have hRvE : Rv = residualStateReservoir r j - ‖u - cSt‖ := hRv
          linarith
        have hurball : ∀ y ∈ Metric.ball u Rv, ‖y - cSt‖ < r := by
          intro y hy
          have h1 := hballsub hy
          rw [Metric.mem_ball, dist_eq_norm] at h1
          have h7 : residualStateReservoir r j < r :=
            lt_of_le_of_lt (hres_le j) (by linarith)
          exact lt_trans h1 h7
        have hdiff : DifferentiableOn ℂ
            (fun v => T.transformCoefficient upper q R ν ((z, w, a), v) -
              p ν ((z, w, a), v)) (Metric.ball u Rv) := by
          intro y hy
          have hmem : ((z, w, a), y) ∈ additiveBParameterDomain T.geometry S T.profileRadius
              T.parameterRadius T.stateRadius upper q R :=
            hdomain w hw y (hurball y hy)
          have hdt : DifferentiableAt ℂ
              (fun v => T.transformCoefficient upper q R ν ((z, w, a), v)) y :=
            differentiableAt_stateIns
              (T.transform_analytic upper q R ν hq hR ((z, w, a), y) hmem).differentiableAt
          have hdp : DifferentiableAt ℂ (fun v => p ν ((z, w, a), v)) y :=
            differentiableAt_statePairIns ((hanalyt ν w hw y (hurball y hy)).1).differentiableAt
          exact (hdt.sub hdp).differentiableWithinAt
        have hcl : closure (Metric.ball u Rv) ⊆ Metric.ball cSt r := by
          have h1 : closure (Metric.ball u Rv) ⊆ Metric.closedBall u Rv :=
            (IsClosed.closure_subset_iff (Metric.isClosed_closedBall (x := u) (ε := Rv))).2
              (Metric.ball_subset_closedBall (x := u) (ε := Rv))
          have h2 : Metric.closedBall u Rv ⊆ Metric.ball cSt r := by
            intro y hy
            rw [Metric.mem_closedBall] at hy
            rw [Metric.mem_ball, dist_eq_norm]
            have htri : ‖y - cSt‖ ≤ ‖y - u‖ + ‖u - cSt‖ := by
              have h5 : y - cSt = (y - u) + (u - cSt) := by ring
              rw [h5]
              exact norm_add_le _ _
            have h3 := hres_lt (k μ)
            rw [hj] at h3
            have h4 : residualStateReservoir r (j + 1) < r := h3
            rw [dist_eq_norm] at hy
            have h7 : residualStateReservoir r j ≤ r / 2 := hres_le j
            linarith [htri, hy, hRv, h7]
          exact Subset.trans h1 h2
        have hgCon : ContinuousOn (fun v => T.transformCoefficient upper q R ν ((z, w, a), v) -
            p ν ((z, w, a), v)) (Metric.ball cSt r) := fun v hv => (hgAt v hv).continuousWithinAt
        have hdcc : DiffContOnCl ℂ
            (fun v => T.transformCoefficient upper q R ν ((z, w, a), v) -
              p ν ((z, w, a), v)) (Metric.ball u Rv) :=
          ⟨hdiff, hgCon.mono hcl⟩
        have hsphere : ∀ y ∈ Metric.sphere u Rv,
            ‖T.transformCoefficient upper q R ν ((z, w, a), y) - p ν ((z, w, a), y)‖ ≤
              (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 := by
          intro y hy
          have hy2 : dist y u = Rv := Metric.mem_sphere.1 hy
          rw [dist_eq_norm] at hy2
          refine hAj y ?_
          have htri : ‖y - cSt‖ ≤ ‖y - u‖ + ‖u - cSt‖ := by
            have h5 : y - cSt = (y - u) + (u - cSt) := by ring
            rw [h5]
            exact norm_add_le _ _
          linarith [htri, hy2, hRv]
        have hcore := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := u) (R := Rv)
          hRvpos hdcc hsphere
        have hApos : 0 ≤ (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 :=
          add_nonneg (mul_nonneg (hbnn ν).1 (Real.exp_nonneg _)) (hbnn ν).2.2.1
        refine hcore.trans ?_
        rw [div_le_iff₀ hRvpos]
        have hgap : cau μ *
            (residualStateReservoir r j - residualStateReservoir r (k μ)) = 1 := by
          rw [hcau]
          dsimp only
          rw [hj, show j + 1 + 2 = j + 3 by omega]
          exact hres_gap j
        have hRvge : residualStateReservoir r j - residualStateReservoir r (k μ) ≤ Rv := by
          rw [hRv]
          linarith [hu.le]
        have hkey : 1 ≤ cau μ * Rv := by
          calc cau μ * Rv ≥ cau μ *
                (residualStateReservoir r j - residualStateReservoir r (k μ)) :=
                mul_le_mul_of_nonneg_left hRvge hcaunn
            _ = 1 := hgap
        calc (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 ≤
              ((b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1) *
                (cau μ * Rv) := le_mul_of_one_le_right hApos hkey
          _ = cau μ * ((b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) +
                (b₂ ν).1) * Rv := by ring
      -- the drift-difference bound, at every point of the square
      have hdrift : ∀ w ∈ residualSquare w₀ P,
          ‖additiveBDriftProduct S (T.transformCoefficient upper q R)
              (T.driftCoefficient upper q R) μ ((z, w, a), u) -
            additiveBDriftProduct S p pc μ ((z, w, a), u)‖ ≤
            cau μ * (Real.exp (-(residualSquareDepth w₀ P w / 4)) *
                residualDriftMajorant S (fun ν => if ν < μ then (b₁ ν).1 else 0) Maj μ +
              residualDriftMajorant S (fun ν => if ν < μ then (b₂ ν).1 else 0) Maj μ) +
            (Real.exp (-(residualSquareDepth w₀ P w / 4)) *
                residualDriftMajorant S β' (fun ν => if ν < μ then (b₁ ν).2 else 0) μ +
              residualDriftMajorant S β' (fun ν => if ν < μ then (b₂ ν).2 else 0) μ) := by
        intro w hw
        have hprodμ : ∏ j, (fun _ => (1 : ℝ)) j ^ μ j = 1 :=
          Finset.prod_eq_one fun j _ => one_pow _
        have hb2 := norm_additiveBDriftProduct_sub_le S
          (T.transformCoefficient upper q R) (T.driftCoefficient upper q R) p pc μ
          ((z, w, a), u) (fun _ => (1 : ℝ)) (fun j => by norm_num)
          (fun ν => if ν < μ then
            (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 else 0)
          Maj β'
          (fun ν => if ν < μ then
            (b₁ ν).2 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).2 else 0)
          (fun ν => by
            split_ifs with hν
            · exact add_nonneg (mul_nonneg (hbnn ν).1 (Real.exp_nonneg _)) (hbnn ν).2.2.1
            · exact le_rfl)
          (fun _ => hMajnneg _)
          (fun _ => hβ' _)
          (fun ν => by
            split_ifs with hν
            · exact add_nonneg (mul_nonneg (hbnn ν).2.1 (Real.exp_nonneg _)) (hbnn ν).2.2.2
            · exact le_rfl)
          (cau μ) hcaunn
          (fun ν => by
            constructor
            · exact differentiableAt_stateIns (T.transform_analytic upper q R ν hq hR
                ((z, w, a), u) (hdomain w hw u hur)).differentiableAt
            · exact differentiableAt_statePairIns
                ((hanalyt ν w hw u hur).1).differentiableAt)
          (fun ν ν' hsum => by
            have hprod1 : ∏ j, (1 : ℝ) ^ μ j = 1 :=
              Finset.prod_eq_one fun j _ => one_pow _
            rw [hprod1, mul_one]
            by_cases hC : T.driftCoefficient upper q R ν' ((z, w, a), u) = 0
            · rw [hC, norm_zero, mul_zero]
              refine mul_nonneg hcaunn ?_
              split_ifs with hν
              · exact mul_nonneg (add_nonneg (mul_nonneg (hbnn ν).1 (Real.exp_nonneg _))
                  (hbnn ν).2.2.1) (hMajnneg ν')
              · simp
            · have hbal := T.drift_positive_balanced_charge upper q R ν' ((z, w, a), u) hC
              have hkν' : 0 < k ν' := hk_pos_of_drift ν' hbal.1 hbal.2
              have hkadd : k ν + k ν' = k μ := by
                have h2 := hk_add ν ν'
                rw [hsum] at h2
                exact h2.symm
              have hνlt : ν < μ := by
                by_contra hcon
                rw [lt_iff_le_and_ne, not_and_or, not_not] at hcon
                rcases hcon with hcon | heq
                · apply hcon
                  refine Pi.le_def.2 ?_
                  intro jx
                  have hjx := congrFun hsum jx
                  rw [Pi.add_apply] at hjx
                  omega
                · have hν'0 : ν' = 0 := by
                    funext jx
                    simp only [Pi.zero_apply]
                    have hjx := congrFun hsum jx
                    rw [Pi.add_apply, heq] at hjx
                    omega
                  rw [hν'0] at hC
                  exact hC (T.drift_support upper q R 0 ((z, w, a), u)
                    (Or.inl (by simp [additiveLeftCharge])))
              have hkν : k ν + 1 ≤ k μ := by omega
              have hca := hderivCauchy w hw ν hkν hνlt
              have hCn : ‖T.driftCoefficient upper q R ν' ((z, w, a), u)‖ ≤ Maj ν' := by
                have hsum2 := htmaj ν' w hw u hur
                exact le_trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hsum2)
                  (le_add_of_nonneg_right (hβp ν'))
              refine (mul_le_mul hca hCn (norm_nonneg _)
                (mul_nonneg hcaunn (add_nonneg (mul_nonneg (hbnn ν).1 (Real.exp_nonneg _))
                  (hbnn ν).2.2.1))).trans ?_
              rw [if_pos hνlt]
              exact le_of_eq (by ring))
          (fun ν ν' hsum => by
            have hprod1 : ∏ j, (1 : ℝ) ^ μ j = 1 :=
              Finset.prod_eq_one fun j _ => one_pow _
            rw [hprod1, mul_one]
            by_cases hν'lt : ν' < μ
            · have hνle : ν ≤ μ := by
                refine Pi.le_def.2 ?_
                intro jx
                have hjx := congrFun hsum jx
                rw [Pi.add_apply] at hjx
                omega
              have hdp : ‖deriv (fun v => p ν ((z, w, a), v)) u‖ ≤ β' ν :=
                (hbound ν (hBdown μ ν hνle hμ) w hw u hur).2.2
              have hDc : ‖T.driftCoefficient upper q R ν' ((z, w, a), u) -
                  pc ν' ((z, w, a), u)‖ ≤
                  (b₁ ν').2 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν').2 :=
                (IH ν' hν'lt w hw u (lt_of_lt_of_le hu (hkμν ν' hν'lt))).2
              exact (mul_le_mul hdp hDc (norm_nonneg _) (hβ' ν)).trans (by
                rw [if_pos hν'lt])
            · have hν'eq : ν' = μ := by
                by_contra hne
                have hle : ν' ≤ μ := by
                  refine Pi.le_def.2 ?_
                  intro jx
                  have hjx := congrFun hsum jx
                  rw [Pi.add_apply] at hjx
                  omega
                exact hν'lt (lt_of_le_of_ne hle hne)
              have hν0 : ν = 0 := by
                funext jx
                simp only [Pi.zero_apply]
                have hjx := congrFun hsum jx
                rw [Pi.add_apply, hν'eq] at hjx
                omega
              have hzero : deriv (fun v => p ν ((z, w, a), v)) u = 0 := by
                have hev : (fun v => p ν ((z, w, a), v)) =ᶠ[nhds u] fun _ => (0 : ℂ) := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds
                    (show u ∈ Metric.ball cSt r by
                      rw [Metric.mem_ball, dist_eq_norm]
                      exact hur)] with v hv
                  rw [Metric.mem_ball, dist_eq_norm] at hv
                  rw [hν0]
                  exact (hsupport 0 w hw v hv).1 himbal0
                have hd0 : HasDerivAt (fun v => p ν ((z, w, a), v)) 0 u :=
                  (hasDerivAt_const (c := (0 : ℂ)) (x := u)).congr_of_eventuallyEq hev
                rw [hd0.deriv]
              rw [hzero, norm_zero, zero_mul]
              refine mul_nonneg (hβ' ν) ?_
              by_cases h : ν' < μ
              · rw [if_pos h]
                exact add_nonneg (mul_nonneg (hbnn ν').2.1 (Real.exp_nonneg _))
                  (hbnn ν').2.2.2
              · rw [if_neg h])
        have hprod1 : ∏ j, (1 : ℝ) ^ μ j = 1 :=
          Finset.prod_eq_one fun j _ => one_pow _
        rw [hprod1, one_mul] at hb2
        have hsplit1 : (fun ν => if ν < μ then
                (b₁ ν).1 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).1 else 0) =
            fun ν => Real.exp (-(residualSquareDepth w₀ P w / 4)) *
                (fun ν => if ν < μ then (b₁ ν).1 else 0) ν +
              (fun ν => if ν < μ then (b₂ ν).1 else 0) ν := by
          funext ν
          dsimp only
          split_ifs with hν <;> ring
        have hsplit2 : (fun ν => if ν < μ then
                (b₁ ν).2 * Real.exp (-(residualSquareDepth w₀ P w / 4)) + (b₂ ν).2 else 0) =
            fun ν => Real.exp (-(residualSquareDepth w₀ P w / 4)) *
                (fun ν => if ν < μ then (b₁ ν).2 else 0) ν +
              (fun ν => if ν < μ then (b₂ ν).2 else 0) ν := by
          funext ν
          dsimp only
          split_ifs with hν <;> ring
        rw [hsplit1, residualDriftMajorant_const_mul_add,
          hsplit2, residualDriftMajorant_const_mul_add_r] at hb2
        exact hb2
      -- the transport equation for the difference and the kernel application
      choose ρsel hρb hρd using fun (w : ℂ) (hw : w ∈ residualSquare w₀ P) =>
        hderiv μ hμ himbal w hw u hur
      set e : ℂ → ℂ := fun w => T.transformCoefficient upper q R μ ((z, w, a), u) -
        p μ ((z, w, a), u) with hedef
      set Z : ℂ → ℂ := fun w => lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)
        (Fin.last S.slow.count) with hZdef
      have heanal : ∀ w ∈ residualSquare w₀ P, AnalyticAt ℂ e w := by
        intro w hw
        have h1 : AnalyticAt ℂ (fun w' => T.transformCoefficient upper q R μ ((z, w', a), u)) w :=
          analyticAt_lateralIns (T.transform_analytic upper q R μ hq hR ((z, w, a), u)
            (hdomain w hw u hur))
        have h2 : AnalyticAt ℂ (fun w' => p μ ((z, w', a), u)) w :=
          analyticAt_pairIns (hanalyt μ w hw u hur).1
        exact h1.sub h2
      have hdere : ∀ w (hw : w ∈ residualSquare w₀ P),
          HasDerivAt e ((additiveBCompositionCoefficient T.geometry S upper q R
              (T.transformCoefficient upper q R) μ ((z, w, a), u) -
            additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, w, a), u)) -
            (additiveBDriftProduct S (T.transformCoefficient upper q R)
                (T.driftCoefficient upper q R) μ ((z, w, a), u) -
              additiveBDriftProduct S p pc μ ((z, w, a), u)) -
            (((additiveImbalance S μ : ℂ) * (1 + lateralSlowProfiles T.geometry S.slow
                  upper q R (z, w, a) (Fin.last S.slow.count)) +
                (additiveFastPower S μ : ℂ) / w) * e w) -
            ρsel w hw) w := by
        intro w hw
        have hdert := T.transform_equation upper q R μ ((z, w, a), u) hq hR himbal
          (hdomain w hw u hur)
        have hderp := hρd w hw
        rw [hedef]
        refine (hdert.sub hderp).congr_deriv ?_
        dsimp only
        ring
      set F : ℂ → ℂ := fun w => deriv e w +
        (((additiveImbalance S μ : ℂ) * (1 + Z w) + (additiveFastPower S μ : ℂ) / w) * e w)
        with hFdef
      have hFeq : ∀ w (hw : w ∈ residualSquare w₀ P),
          F w = (additiveBCompositionCoefficient T.geometry S upper q R
              (T.transformCoefficient upper q R) μ ((z, w, a), u) -
            additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, w, a), u)) -
            (additiveBDriftProduct S (T.transformCoefficient upper q R)
                (T.driftCoefficient upper q R) μ ((z, w, a), u) -
              additiveBDriftProduct S p pc μ ((z, w, a), u)) - ρsel w hw := by
        intro w hw
        have h1 := (hdere w hw).deriv
        rw [hFdef]
        dsimp only
        rw [h1, hZdef]
        dsimp only
        ring
      have hdomw : ∀ w ∈ residualSquare w₀ P, w ∈ T.geometry.domain upper q R := by
        intro w hw
        have hx := hdomain w hw u hur
        simp only [additiveBParameterDomain, Set.mem_setOf_eq] at hx
        exact hx.2.1
      have hZcont : ContinuousOn Z (residualSquare w₀ P) := fun w hw =>
        (lateralProfile_last_analyticAt T.geometry S.slow upper q R hq hR z a
          (hdomw w hw)).continuousAt.continuousWithinAt
      have hZq : ∀ w ∈ residualSquare w₀ P, ‖Z w‖ ≤ 1 / 4 := by
        intro w hw
        have h1 := hprof w hw u hur
        have h2 : ‖Z w‖ ≤ ‖lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)‖ := by
          rw [hZdef]
          exact norm_le_pi_norm _ _
        exact le_of_lt ((lt_of_le_of_lt h2 h1).trans_le (min_le_right _ _))
      have hecont : ContinuousOn e (residualSquare w₀ P) :=
        fun w hw => ((heanal w hw).differentiableAt.continuousAt).continuousWithinAt
      have hzc : ∀ w ∈ residualSquare w₀ P, ContinuousAt (fun w' => (1 / w' : ℂ)) w :=
        fun w hw => continuousAt_const.div continuous_id.continuousAt (hσne w hw)
      have hFcont : ContinuousOn F (residualSquare w₀ P) := by
        intro w hw
        have hd : ContinuousAt (deriv e) w := (AnalyticAt.deriv (heanal w hw)).continuousAt
        have hZc : ContinuousAt Z w :=
          (lateralProfile_last_analyticAt T.geometry S.slow upper q R hq hR z a
            (hdomw w hw)).continuousAt
        have hzc' := hzc w hw
        have hdiag : ContinuousAt (fun w' => ((additiveImbalance S μ : ℂ) * (1 + Z w') +
            (additiveFastPower S μ : ℂ) / w')) w := by
          have h1 : ContinuousAt (fun w' => (additiveImbalance S μ : ℂ) * (1 + Z w')) w :=
            (continuousAt_const : ContinuousAt (fun _ : ℂ => (additiveImbalance S μ : ℂ)) w).mul
              ((continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) w).add hZc)
          have h2 : ContinuousAt (fun w' => (additiveFastPower S μ : ℂ) / w') w := by
            have h3 : ContinuousAt (fun w' => (additiveFastPower S μ : ℂ) * ((1 : ℂ) / w')) w :=
              (continuousAt_const :
                ContinuousAt (fun _ : ℂ => ((additiveFastPower S μ : ℝ) : ℂ)) w).mul hzc'
            convert h3 using 1
            funext w'
            ring
          exact h1.add h2
        have hFgoal : ContinuousAt (fun w' => deriv e w' + (((additiveImbalance S μ : ℂ) *
            (1 + Z w') + (additiveFastPower S μ : ℂ) / w') * e w')) w :=
          hd.add (hdiag.mul ((heanal w hw).differentiableAt.continuousAt))
        exact hFgoal.continuousWithinAt
      have hederiv : ∀ w ∈ residualSquare w₀ P,
          HasDerivAt e (F w - (((additiveImbalance S μ : ℂ) * (1 + Z w) +
            (additiveFastPower S μ : ℂ) / w) * e w)) w := by
        intro w hw
        have hd := hdere w hw
        have hval : F w - (((additiveImbalance S μ : ℂ) * (1 + Z w) +
            (additiveFastPower S μ : ℂ) / w) * e w) = deriv e w := by
          rw [hFdef, hZdef]
          dsimp only
          ring
        rw [hval]
        exact hd.differentiableAt.hasDerivAt
      have hestart : ∀ w ∈ residualSquare w₀ P,
          ‖e (residualSquareStart w₀ P (additiveImbalance S μ) w)‖ ≤ Maj μ := by
        intro w hw
        obtain ⟨hre, him⟩ := hw
        have hmem : residualSquareStart w₀ P (additiveImbalance S μ) w ∈ residualSquare w₀ P := by
          constructor
          · dsimp only [residualSquare, residualSquareStart]
            split_ifs with hd <;> simp [hP.le, abs_of_nonneg]
          · dsimp only [residualSquare, residualSquareStart]
            exact him
        have h1 : ‖T.transformCoefficient upper q R μ
            ((z, residualSquareStart w₀ P (additiveImbalance S μ) w, a), u)‖ ≤
            T.majorant (residualLeftPart μ) (residualRightPart μ) :=
          le_trans (le_add_of_nonneg_right (norm_nonneg _))
            (htmaj μ (residualSquareStart w₀ P (additiveImbalance S μ) w) hmem u hur)
        have h2 : ‖p μ ((z, residualSquareStart w₀ P (additiveImbalance S μ) w, a), u)‖ ≤
            βp μ := (hbound μ hμ (residualSquareStart w₀ P (additiveImbalance S μ) w) hmem
          u hur).1
        have h3 : ‖T.transformCoefficient upper q R μ
              ((z, residualSquareStart w₀ P (additiveImbalance S μ) w, a), u) -
            p μ ((z, residualSquareStart w₀ P (additiveImbalance S μ) w, a), u)‖ ≤
            T.majorant (residualLeftPart μ) (residualRightPart μ) + βp μ :=
          (norm_sub_le _ _).trans (add_le_add h1 h2)
        rw [hedef]
        exact h3
      have hFbound : ∀ w ∈ residualSquare w₀ P,
          ‖F w‖ ≤ (residualCompositionLinear S (residualFieldMajorant S) Maj
              (fun ν => if ν < μ then (b₁ ν).1 else 0) μ +
              (cau μ * residualDriftMajorant S
                (fun ν => if ν < μ then (b₁ ν).1 else 0) Maj μ +
                residualDriftMajorant S β' (fun ν => if ν < μ then (b₁ ν).2 else 0) μ)) *
            Real.exp (-(residualSquareDepth w₀ P w / 4)) +
            (Mres μ + (residualCompositionLinear S (residualFieldMajorant S) Maj
              (fun ν => if ν < μ then (b₂ ν).1 else 0) μ +
              (cau μ * residualDriftMajorant S
                (fun ν => if ν < μ then (b₂ ν).1 else 0) Maj μ +
                residualDriftMajorant S β' (fun ν => if ν < μ then (b₂ ν).2 else 0) μ))) := by
        intro w hw
        rw [hFeq w hw]
        have h1 := hcomp w hw
        have h2 := hdrift w hw
        have h3 : ‖ρsel w hw‖ ≤ Mres μ := hρb w hw
        have h4 : ‖additiveBCompositionCoefficient T.geometry S upper q R
                (T.transformCoefficient upper q R) μ ((z, w, a), u) -
              additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, w, a), u) -
              (additiveBDriftProduct S (T.transformCoefficient upper q R)
                  (T.driftCoefficient upper q R) μ ((z, w, a), u) -
                additiveBDriftProduct S p pc μ ((z, w, a), u))‖ ≤
            ‖additiveBCompositionCoefficient T.geometry S upper q R
                (T.transformCoefficient upper q R) μ ((z, w, a), u) -
              additiveBCompositionCoefficient T.geometry S upper q R p μ ((z, w, a), u)‖ +
            ‖additiveBDriftProduct S (T.transformCoefficient upper q R)
                (T.driftCoefficient upper q R) μ ((z, w, a), u) -
              additiveBDriftProduct S p pc μ ((z, w, a), u)‖ := norm_sub_le _ _
        refine (((norm_sub_le _ _).trans (add_le_add h4 h3)).trans
          (add_le_add (add_le_add h1 h2) (le_refl _))).trans_eq ?_
        ring
      have hker := hkernel (additiveImbalance S μ) himbal ((additiveFastPower S μ : ℝ))
        (hBpower μ hμ himbal) w₀ P hP hPw hwK Z e F (Maj μ)
        (residualCompositionLinear S (residualFieldMajorant S) Maj
          (fun ν => if ν < μ then (b₁ ν).1 else 0) μ +
          (cau μ * residualDriftMajorant S (fun ν => if ν < μ then (b₁ ν).1 else 0) Maj μ +
            residualDriftMajorant S β' (fun ν => if ν < μ then (b₁ ν).2 else 0) μ))
        (Mres μ + (residualCompositionLinear S (residualFieldMajorant S) Maj
          (fun ν => if ν < μ then (b₂ ν).1 else 0) μ +
          (cau μ * residualDriftMajorant S (fun ν => if ν < μ then (b₂ ν).1 else 0) Maj μ +
            residualDriftMajorant S β' (fun ν => if ν < μ then (b₂ ν).2 else 0) μ)))
        (hMajnneg μ)
        (add_nonneg (residualCompositionLinear_nonneg (residualFieldMajorant S)
          (fun α => residualFieldMajorant_nonneg S α) Maj _ hMajnneg hδ₁nnup μ)
          (add_nonneg (mul_nonneg hcaunn (residualDriftMajorant_nonneg
            (fun ν => if ν < μ then (b₁ ν).1 else 0) Maj hδ₁nnup hMajnneg μ))
            (residualDriftMajorant_nonneg β'
              (fun ν => if ν < μ then (b₁ ν).2 else 0) hβ' hδ₁cnup μ)))
        (add_nonneg (hMres μ)
          (add_nonneg (residualCompositionLinear_nonneg (residualFieldMajorant S)
            (fun α => residualFieldMajorant_nonneg S α) Maj _ hMajnneg hδ₂nnup μ)
            (add_nonneg (mul_nonneg hcaunn (residualDriftMajorant_nonneg
              (fun ν => if ν < μ then (b₂ ν).1 else 0) Maj hδ₂nnup hMajnneg μ))
              (residualDriftMajorant_nonneg β'
                (fun ν => if ν < μ then (b₂ ν).2 else 0) hβ' hδ₂cnup μ))))
        hZcont hZq hFcont hFbound hecont hederiv hestart
      have hfinal := hker σ hσ
      have hu₁ := residualForcedDifferenceBound_fst (residualFieldMajorant S)
        (fun _ => J₀) cau Maj (fun _ => 0) Maj Maj β' μ
      rw [← hb₁] at hu₁
      have hu₂ := residualForcedDifferenceBound_fst (residualFieldMajorant S)
        (fun _ => J₀) cau Mres Mres Maj Maj β' μ
      rw [← hb₂] at hu₂
      have hzeroDrift : ‖T.driftCoefficient upper q R μ ((z, σ, a), u) -
          pc μ ((z, σ, a), u)‖ ≤
          (b₁ μ).2 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ μ).2 := by
        rw [T.drift_support upper q R μ ((z, σ, a), u) (Or.inr himbal),
          (hsupport μ σ hσ u hur).2 (Or.inr himbal), sub_zero, norm_zero]
        exact add_nonneg (mul_nonneg (hbnn μ).2.1 (Real.exp_nonneg _)) (hbnn μ).2.2.2
      exact ⟨hfinal.trans_eq (by
        rw [hu₁, if_pos himbal, hu₂, if_pos himbal]
        ring), hzeroDrift⟩
    · -- the balanced index
      have himbal0 : additiveImbalance S μ = 0 := by
        by_contra hcon
        exact himbal hcon
      refine ⟨?_, ?_⟩
      · rw [T.transform_balanced upper q R μ ((z, σ, a), u) himbal0,
          (hsupport μ σ hσ u hur).1 himbal0, sub_zero, norm_zero]
        exact add_nonneg (mul_nonneg (hbnn μ).1 (Real.exp_nonneg _)) (hbnn μ).2.2.1
      · by_cases hleft : 0 < additiveLeftCharge S μ
        · have hEq : T.driftCoefficient upper q R μ ((z, σ, a), u) =
              additiveBCompositionCoefficient T.geometry S upper q R
                (T.transformCoefficient upper q R) μ ((z, σ, a), u) := by
            rw [T.drift_equation upper q R μ ((z, σ, a), u) hq hR hxdom, if_pos himbal0]
          have hdef := hdefect μ hμ himbal0 hleft σ hσ u hur
          have hkey := hcomp σ hσ
          have hu₁s := residualForcedDifferenceBound_snd (residualFieldMajorant S)
            (fun _ => J₀) cau Maj (fun _ => 0) Maj Maj β' μ
          rw [← hb₁] at hu₁s
          have hu₂s := residualForcedDifferenceBound_snd (residualFieldMajorant S)
            (fun _ => J₀) cau Mres Mres Maj Maj β' μ
          rw [← hb₂] at hu₂s
          have hsplit : T.driftCoefficient upper q R μ ((z, σ, a), u) - pc μ ((z, σ, a), u) =
              (additiveBCompositionCoefficient T.geometry S upper q R
                  (T.transformCoefficient upper q R) μ ((z, σ, a), u) -
                additiveBCompositionCoefficient T.geometry S upper q R p μ
                  ((z, σ, a), u)) -
              (pc μ ((z, σ, a), u) - additiveBCompositionCoefficient T.geometry S
                upper q R p μ ((z, σ, a), u)) := by
            rw [hEq]
            ring
          rw [hsplit]
          refine ((norm_sub_le _ _).trans (add_le_add hkey hdef)).trans_eq ?_
          rw [hu₁s, hu₂s]
          rw [if_pos ⟨himbal0, hleft⟩, if_pos ⟨himbal0, hleft⟩]
          ring
        · have hleft0 : additiveLeftCharge S μ = 0 := by
            by_contra hcon
            exact hleft (Nat.pos_of_ne_zero hcon)
          rw [T.drift_support upper q R μ ((z, σ, a), u) (Or.inl hleft0),
            (hsupport μ σ hσ u hur).2 (Or.inl hleft0), sub_zero, norm_zero]
          exact add_nonneg (mul_nonneg (hbnn μ).2.1 (Real.exp_nonneg _)) (hbnn μ).2.2.2
  intro μ hμ σ hσ u hu kind
  have h := main μ hμ σ hσ u hu
  rcases kind with _ | _
  · show ‖T.driftCoefficient upper q R μ ((z, σ, a), u) - pc μ ((z, σ, a), u)‖ ≤
      (b₁ μ).2 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ μ).2
    exact h.2
  · show ‖T.transformCoefficient upper q R μ ((z, σ, a), u) - p μ ((z, σ, a), u)‖ ≤
      (b₁ μ).1 * Real.exp (-(residualSquareDepth w₀ P σ / 4)) + (b₂ μ).1
    exact h.1

end Hilbert16.AdditiveB
