import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanAdd
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.BoxMono
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.Basic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.CauchyEval
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.PureLeftState
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyInitial
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamComp
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamDeriv
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerTransformZero
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualPureLeft
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Parametric inner inverse and atomicity of initial dummy-charge coefficients

1. Parametric inner inverse `SlowChargeInnerParam.exists_inv_one_add` for `(1 + F)⁻¹` when
   `‖F.inner‖ ≤ 1 / 3` and `‖F.innerFormal 0‖ ≤ 1 / 3`.
2. Atomicity of the inner state Taylor derivatives `isAtomic_inner_rightTail_deriv`, the reciprocal
   `(1 + ∂_v τ_0 (u 0 0))⁻¹`, and `stateTaylorCoeff (innerChargeCoeff ...)` at `u 0 0`.
3. Triangular recursion `isAtomic_initial_coeff` and `isAtomic_initial_coeffMonomials` for the
   initial dummy-charge coefficients and their weighted monomials.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveAChargeRadius InnerValid SlowChargeInner
  SlowChargeInnerLink chargeArguments chargePower chargePrefactor inverseAction)
open scoped BigOperators

/-! ### 1. Polynomial and Cauchy helpers for `SlowChargeInnerParam.exists_inv_one_add` -/

private lemma continuousOn_polynomial_eval (P : Polynomial ℂ) (s : Set ℂ) :
    ContinuousOn (fun t => P.eval t) s := by
  have heq : (fun t => P.eval t) =
      fun t => ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * t ^ n := by
    ext t
    exact P.eval_eq_sum_range t
  rw [heq]
  exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul (continuousOn_id.pow n)

private lemma cauchyTaylorCoeff_polynomial_eval {ρ : ℝ} (hρ : 0 < ρ)
    (P : Polynomial ℂ) (k : ℕ) :
    cauchyTaylorCoeff ρ (fun t => P.eval t) k = P.coeff k := by
  have heval : (fun t => P.eval t) =
      fun t => ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n * t ^ n := by
    ext t
    exact P.eval_eq_sum_range t
  rw [heval, cauchyTaylorCoeff_finset_sum hρ (Finset.range (P.natDegree + 1))
    (fun n t => P.coeff n * t ^ n)
    (fun n _ => continuousOn_const.mul (continuousOn_id.pow n)) k]
  have hterm : ∀ n ∈ Finset.range (P.natDegree + 1),
      cauchyTaylorCoeff ρ (fun t => P.coeff n * t ^ n) k =
        if n = k then P.coeff n else 0 :=
    fun n _ => cauchyTaylorCoeff_monomial hρ (P.coeff n) n k
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < P.natDegree + 1
  · have hmem : k ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr hk
    rw [Finset.sum_ite_eq' _ _ _]
    simp [hmem]
  · rw [Finset.sum_eq_zero]
    · symm
      exact P.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro n hn
      have hn_lt : n < P.natDegree + 1 := Finset.mem_range.mp hn
      have hne : n ≠ k := by omega
      simp [hne]

private lemma coeff_pow_congr_le {Q₁ Q₂ : Polynomial ℂ} {k : ℕ}
    (h : ∀ j ≤ k, Q₁.coeff j = Q₂.coeff j) :
    ∀ m : ℕ, ∀ j ≤ k, (Q₁ ^ m).coeff j = (Q₂ ^ m).coeff j
  | 0, j, _ => by simp
  | m + 1, j, hj => by
      rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hab_eq : ab.1 + ab.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [coeff_pow_congr_le h m ab.1 (by omega), h ab.2 (by omega)]

private lemma succ_pow_le_exp_mul_fact_local (N : ℕ) :
    ((N : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) + 1) * (N.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ) + 1) (by positivity) (N + 1)
  have hf : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [hf, div_le_iff₀ (mul_pos hpos hfpos)] at h
  have hpow : ((N : ℝ) + 1) ^ (N + 1) = ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1) := pow_succ _ _
  rw [hpow] at h
  refine le_of_mul_le_mul_right ?_ hpos
  calc ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1)
      ≤ Real.exp ((N : ℝ) + 1) * (((N : ℝ) + 1) * (N.factorial : ℝ)) := h
    _ = Real.exp ((N : ℝ) + 1) * (N.factorial : ℝ) * ((N : ℝ) + 1) := by ring

private lemma geom_sum_half_le_two (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h := geom_sum_mul (1 / 2 : ℝ) n
  have hn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma analyticAt_poly_pow_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : E → Polynomial ℂ} {x : E}
    (hQ : ∀ j, AnalyticAt ℂ (fun y => (Q y).coeff j) x) :
    ∀ m j, AnalyticAt ℂ (fun y => ((Q y) ^ m).coeff j) x
  | 0, j => by
      have : (fun y => ((Q y) ^ 0).coeff j) = fun _ => (1 : Polynomial ℂ).coeff j := by simp
      rw [this]; exact analyticAt_const
  | m + 1, j => by
      have hmul : (fun y => ((Q y) ^ (m + 1)).coeff j) =
          fun y => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j,
            ((Q y) ^ m).coeff ab.1 * (Q y).coeff ab.2 := by
        ext y
        rw [pow_succ, Polynomial.coeff_mul]
      rw [hmul]
      exact Finset.analyticAt_fun_sum _ fun ab _ =>
        (analyticAt_poly_pow_coeff hQ m ab.1).mul (hQ ab.2)

/-- Formal coefficient polynomial of `(1 + ∑_j F_j t^j)⁻¹` at `t^k`, defined algebraically via
the truncated geometric series around `1 + F_0`. -/
private def invOneAddFormalPoly {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper) (J k : ℕ)
    (z : ℂ) (w : ComplexSpace a) (u : ℂ) : Polynomial ℂ :=
  let c₀ := (1 + F.innerFormal 0 z w u)⁻¹
  let QJ : Polynomial ℂ :=
    ∑ j ∈ (Finset.range J).erase 0, Polynomial.monomial j (F.innerFormal j z w u)
  ∑ m ∈ Finset.range (k + 1), Polynomial.C (c₀ * (-c₀) ^ m) * QJ ^ m

private def invOneAddTrunc {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper) (J : ℕ)
    (z : ℂ) (w : ComplexSpace a) (u t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, F.innerFormal j z w u * t ^ j

private lemma invOneAdd_one_add_lo {x : ℂ} (hx : ‖x‖ ≤ 1 / 3) :
    (2 / 3 : ℝ) ≤ ‖1 + x‖ ∧ 1 + x ≠ 0 ∧ ‖(1 + x)⁻¹‖ ≤ 3 / 2 := by
  have hlo : (2 / 3 : ℝ) ≤ ‖1 + x‖ := by
    have h1 : (1 : ℝ) = ‖(1 + x) - x‖ := by simp
    have h2 : ‖(1 + x) - x‖ ≤ ‖1 + x‖ + ‖x‖ := norm_sub_le _ _
    linarith
  have hne : 1 + x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv : ‖(1 + x)⁻¹‖ ≤ 3 / 2 := by
    rw [norm_inv]
    calc (‖1 + x‖)⁻¹ ≤ ((2 / 3 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hlo
      _ = 3 / 2 := by norm_num
  exact ⟨hlo, hne, hinv⟩

private lemma invOneAdd_PJ_disc {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (hF_0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ),
      ‖z‖ < F.formalRadius → w ∈ room → u ∈ Metric.ball F.center F.radius →
        ‖F.innerFormal 0 z w u‖ ≤ 1 / 3)
    {J : ℕ} (hJ1 : 1 ≤ J) {z : ℂ} (hz : ‖z‖ < F.formalRadius)
    {w : ComplexSpace a} (hw : w ∈ room) {u : ℂ} (hu : u ∈ Metric.ball F.center F.radius)
    {t : ℂ} (ht : ‖t‖ ≤ 1 / (8 * F.gevrey ^ 2 * (J : ℝ))) :
    ‖invOneAddTrunc F J z w u t - F.innerFormal 0 z w u‖ ≤ 1 / 4 ∧
    (5 / 12 : ℝ) ≤ ‖1 + invOneAddTrunc F J z w u t‖ ∧
    1 + invOneAddTrunc F J z w u t ≠ 0 ∧
    ‖(1 + invOneAddTrunc F J z w u t)⁻¹‖ ≤ 3 := by
  set g := F.gevrey
  have hg1 : 1 ≤ g := F.one_le_gevrey
  have hg_pos : 0 < g := by linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hsub : invOneAddTrunc F J z w u t - F.innerFormal 0 z w u =
      ∑ j ∈ (Finset.range J).erase 0, F.innerFormal j z w u * t ^ j := by
    unfold invOneAddTrunc
    have h0 : 0 ∈ Finset.range J := Finset.mem_range.mpr hJ1
    rw [← Finset.add_sum_erase _ _ h0]
    simp
  have hdiff_le : ‖invOneAddTrunc F J z w u t - F.innerFormal 0 z w u‖ ≤ 1 / 4 := by
    rw [hsub]
    calc ‖∑ j ∈ (Finset.range J).erase 0, F.innerFormal j z w u * t ^ j‖
        ≤ ∑ j ∈ (Finset.range J).erase 0, ‖F.innerFormal j z w u * t ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ (Finset.range J).erase 0, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < J := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
          have hj_ge1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj)
          have hj_le : j ≤ J := hj_lt.le
          have hfact : (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by
            exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj_le j)
          have hFbd := F.innerFormal_bound j z w u hz hw hu
          rw [norm_mul, norm_pow]
          have ht_pow : ‖t‖ ^ j ≤ (1 / (8 * g ^ 2 * (J : ℝ))) ^ j :=
            pow_le_pow_left₀ (norm_nonneg t) ht j
          have hprod : ‖F.innerFormal j z w u‖ * ‖t‖ ^ j ≤
              g ^ (j + 1) * (J : ℝ) ^ j * (1 / (8 * g ^ 2 * (J : ℝ))) ^ j := by
            calc ‖F.innerFormal j z w u‖ * ‖t‖ ^ j
                ≤ (g ^ (j + 1) * (j.factorial : ℝ)) * (1 / (8 * g ^ 2 * (J : ℝ))) ^ j :=
                  mul_le_mul hFbd ht_pow (by positivity) (by positivity)
              _ ≤ (g ^ (j + 1) * (J : ℝ) ^ j) * (1 / (8 * g ^ 2 * (J : ℝ))) ^ j :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hfact (by positivity)) (by positivity)
          have hsimp : g ^ (j + 1) * (J : ℝ) ^ j * (1 / (8 * g ^ 2 * (J : ℝ))) ^ j =
              g * (1 / (8 * g)) ^ j := by
            rw [pow_succ', mul_assoc g (g ^ j) ((J : ℝ) ^ j), ← mul_pow,
              mul_assoc g ((g * (J : ℝ)) ^ j), ← mul_pow]
            congr 1
            have hg_ne : g ≠ 0 := hg_pos.ne'
            have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
            congr 1
            field_simp [hg_ne, hJ_ne]
          have hj_split : j = (j - 1) + 1 := (Nat.sub_add_cancel hj_ge1).symm
          have hstep : g * (1 / (8 * g)) ^ j ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
            rw [hj_split, pow_succ']
            have h18g : 1 / (8 * g) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            have hpow_le : (1 / (8 * g)) ^ (j - 1) ≤ (1 / 2 : ℝ) ^ (j - 1) :=
              pow_le_pow_left₀ (by positivity) h18g _
            have hlead : g * (1 / (8 * g)) = 1 / 8 := by
              have hg_ne : g ≠ 0 := hg_pos.ne'
              field_simp [hg_ne]
            calc g * ((1 / (8 * g)) * (1 / (8 * g)) ^ (j - 1))
                = (g * (1 / (8 * g))) * (1 / (8 * g)) ^ (j - 1) := by ring
              _ = (1 / 8 : ℝ) * (1 / (8 * g)) ^ (j - 1) := by rw [hlead]
              _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) :=
                  mul_le_mul_of_nonneg_left hpow_le (by norm_num)
          exact hprod.trans (hsimp.le.trans hstep)
      _ ≤ (1 / 8 : ℝ) * ∑ m ∈ Finset.range (J - 1), (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          have hbij : ∑ j ∈ (Finset.range J).erase 0, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) =
              ∑ m ∈ Finset.range (J - 1), (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj
              have hj_lt : j < J := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
              have hj_ge1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj)
              exact Finset.mem_range.mpr (by omega)
            · intro j1 hj1 j2 hj2 heq
              have h1 : 1 ≤ j1 := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj1)
              have h2 : 1 ≤ j2 := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj2)
              omega
            · intro m hm
              have hm_lt : m < J - 1 := Finset.mem_range.mp hm
              refine ⟨m + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩,
                by omega⟩
            · intro j _; rfl
          rw [hbij]
      _ ≤ (1 / 8 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (geom_sum_half_le_two (J - 1)) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hF0_bd := hF_0 z w u hz hw hu
  have hPJ_bd : ‖invOneAddTrunc F J z w u t‖ ≤ 7 / 12 := by
    calc ‖invOneAddTrunc F J z w u t‖
        = ‖(invOneAddTrunc F J z w u t - F.innerFormal 0 z w u) + F.innerFormal 0 z w u‖ := by
          congr 1; ring
      _ ≤ ‖invOneAddTrunc F J z w u t - F.innerFormal 0 z w u‖ + ‖F.innerFormal 0 z w u‖ :=
          norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 3 := add_le_add hdiff_le hF0_bd
      _ = 7 / 12 := by norm_num
  have hlo : (5 / 12 : ℝ) ≤ ‖1 + invOneAddTrunc F J z w u t‖ := by
    have h1 : (1 : ℝ) = ‖(1 + invOneAddTrunc F J z w u t) - invOneAddTrunc F J z w u t‖ := by simp
    have h2 : ‖(1 + invOneAddTrunc F J z w u t) - invOneAddTrunc F J z w u t‖ ≤
        ‖1 + invOneAddTrunc F J z w u t‖ + ‖invOneAddTrunc F J z w u t‖ :=
      norm_sub_le _ _
    linarith
  have hne : 1 + invOneAddTrunc F J z w u t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv : ‖(1 + invOneAddTrunc F J z w u t)⁻¹‖ ≤ 3 := by
    rw [norm_inv]
    calc (‖1 + invOneAddTrunc F J z w u t‖)⁻¹ ≤ ((5 / 12 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hlo
      _ ≤ 3 := by norm_num
  exact ⟨hdiff_le, hlo, hne, hinv⟩

private lemma invOneAdd_cauchy_id {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (hF_0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ),
      ‖z‖ < F.formalRadius → w ∈ room → u ∈ Metric.ball F.center F.radius →
        ‖F.innerFormal 0 z w u‖ ≤ 1 / 3)
    {J k : ℕ} (hkJ : k < J) {z : ℂ} (hz : ‖z‖ < F.formalRadius)
    {w : ComplexSpace a} (hw : w ∈ room) {u : ℂ} (hu : u ∈ Metric.ball F.center F.radius) :
    let σJ : ℝ := 1 / (12 * F.gevrey ^ 2 * (J : ℝ))
    (invOneAddFormalPoly F (k + 1) k z w u).coeff k =
      cauchyTaylorCoeff σJ (fun t => (1 + invOneAddTrunc F J z w u t)⁻¹) k := by
  intro σJ
  set g := F.gevrey
  have hg_pos : 0 < g := lt_of_lt_of_le zero_lt_one F.one_le_gevrey
  have hJ1 : 1 ≤ J := by omega
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hσ_pos : 0 < σJ := by dsimp [σJ]; positivity
  set R_disc : ℝ := 1 / (8 * g ^ 2 * (J : ℝ))
  have hσ_lt_R : σJ < R_disc := by
    dsimp [σJ, R_disc]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hg_pos]
  obtain ⟨_, hne0, _⟩ := invOneAdd_one_add_lo (hF_0 z w u hz hw hu)
  let c₀ : ℂ := (1 + F.innerFormal 0 z w u)⁻¹
  let SJ : Polynomial ℂ :=
    ∑ j ∈ (Finset.range J).erase 0, Polynomial.monomial (j - 1) (F.innerFormal j z w u)
  let QJ : Polynomial ℂ :=
    ∑ j ∈ (Finset.range J).erase 0, Polynomial.monomial j (F.innerFormal j z w u)
  have hQJ_eval : ∀ t : ℂ, QJ.eval t = invOneAddTrunc F J z w u t - F.innerFormal 0 z w u := by
    intro t
    have h0 : 0 ∈ Finset.range J := Finset.mem_range.mpr hJ1
    dsimp only [QJ]
    unfold invOneAddTrunc
    rw [← Finset.add_sum_erase _ _ h0, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_monomial]
  have hSJ_mul : ∀ t : ℂ, t * SJ.eval t = QJ.eval t := by
    intro t
    dsimp only [SJ, QJ]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj)
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    have hpow : t * (F.innerFormal j z w u * t ^ (j - 1)) =
        F.innerFormal j z w u * (t ^ (j - 1) * t) := by ring
    rw [hpow, ← pow_succ, Nat.sub_add_cancel hj1]
  let H_rem : ℂ → ℂ := fun t => (-c₀ * SJ.eval t) ^ (k + 1) * (1 + invOneAddTrunc F J z w u t)⁻¹
  have hH_an : AnalyticOnNhd ℂ H_rem (Metric.ball 0 R_disc) := by
    intro t ht
    have ht_le : ‖t‖ ≤ R_disc := (by simpa [Metric.mem_ball] using ht : ‖t‖ < R_disc).le
    have hne_t := (invOneAdd_PJ_disc F hF_0 hJ1 hz hw hu ht_le).2.2.1
    have hPJ_an : AnalyticAt ℂ (fun x : ℂ => invOneAddTrunc F J z w u x) t := by
      unfold invOneAddTrunc
      exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_id.pow j)
    have hSJ_an : AnalyticAt ℂ (fun x : ℂ => SJ.eval x) t := by
      have heq_SJ : (fun x : ℂ => SJ.eval x) =
          fun x => ∑ j ∈ (Finset.range J).erase 0, F.innerFormal j z w u * x ^ (j - 1) := by
        ext x
        simp [SJ, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [heq_SJ]
      exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_id.pow _)
    exact ((analyticAt_const.mul hSJ_an).pow (k + 1)).mul ((analyticAt_const.add hPJ_an).inv hne_t)
  have hdecomp : ∀ t ∈ Metric.ball (0 : ℂ) R_disc,
      (1 + invOneAddTrunc F J z w u t)⁻¹ =
        (invOneAddFormalPoly F J k z w u).eval t + t ^ (k + 1) * H_rem t := by
    intro t ht
    have ht_le : ‖t‖ ≤ R_disc := (by simpa [Metric.mem_ball] using ht : ‖t‖ < R_disc).le
    have hne_t := (invOneAdd_PJ_disc F hF_0 hJ1 hz hw hu ht_le).2.2.1
    let r_t : ℂ := -c₀ * QJ.eval t
    have h1_sub_r : (1 + F.innerFormal 0 z w u) * (1 - r_t) = 1 + invOneAddTrunc F J z w u t := by
      dsimp only [r_t, c₀]
      rw [hQJ_eval t]
      field_simp [hne0]
      ring
    have hgeom := geom_sum_mul_neg r_t (k + 1)
    have hmul1 : c₀ * ((1 + F.innerFormal 0 z w u) * (1 - r_t)) *
        (∑ m ∈ Finset.range (k + 1), r_t ^ m) = 1 - r_t ^ (k + 1) := by
      have hc0_mul : c₀ * (1 + F.innerFormal 0 z w u) = 1 := inv_mul_cancel₀ hne0
      calc c₀ * ((1 + F.innerFormal 0 z w u) * (1 - r_t)) *
            (∑ m ∈ Finset.range (k + 1), r_t ^ m)
          = (c₀ * (1 + F.innerFormal 0 z w u)) *
              ((1 - r_t) * ∑ m ∈ Finset.range (k + 1), r_t ^ m) := by ring
        _ = 1 * (1 - r_t ^ (k + 1)) := by rw [hc0_mul, mul_comm (1 - r_t), hgeom]
        _ = 1 - r_t ^ (k + 1) := one_mul _
    rw [h1_sub_r] at hmul1
    have hinv_eq : (1 + invOneAddTrunc F J z w u t)⁻¹ =
        c₀ * (∑ m ∈ Finset.range (k + 1), r_t ^ m) +
          r_t ^ (k + 1) * (1 + invOneAddTrunc F J z w u t)⁻¹ := by
      field_simp [hne_t]
      linear_combination (hmul1).symm
    have hpoly_eq : (invOneAddFormalPoly F J k z w u).eval t =
        c₀ * ∑ m ∈ Finset.range (k + 1), r_t ^ m := by
      unfold invOneAddFormalPoly
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      dsimp only [r_t, c₀, QJ]
      rw [mul_pow]
      ring
    have hrem_eq : r_t ^ (k + 1) * (1 + invOneAddTrunc F J z w u t)⁻¹ =
        t ^ (k + 1) * H_rem t := by
      dsimp only [r_t, H_rem]
      rw [← hSJ_mul t]
      ring
    rw [hinv_eq, hpoly_eq, hrem_eq]
  have hrem_zero : cauchyTaylorCoeff σJ (fun t => t ^ (k + 1) * H_rem t) k = 0 := by
    unfold cauchyTaylorCoeff
    have hcongr : Set.EqOn (fun t : ℂ => t⁻¹ ^ (k + 1) * (t ^ (k + 1) * H_rem t)) H_rem
        (Metric.sphere (0 : ℂ) σJ) := by
      intro t ht
      dsimp only
      have ht_ne : t ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at ht
        exact norm_ne_zero_iff.mp (ht ▸ hσ_pos.ne')
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht_ne), one_mul]
    rw [circleIntegral.integral_congr hσ_pos.le hcongr]
    have hc : ContinuousOn H_rem (Metric.closedBall 0 σJ) :=
      hH_an.continuousOn.mono (Metric.closedBall_subset_ball hσ_lt_R)
    have hd : ∀ t ∈ Metric.ball (0 : ℂ) σJ \ (∅ : Set ℂ), DifferentiableAt ℂ H_rem t :=
      fun t ht => (hH_an t (Metric.ball_subset_ball hσ_lt_R.le ht.1)).differentiableAt
    have hint0 := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hσ_pos.le Set.countable_empty hc hd
    rw [hint0, mul_zero]
  have hsph_sub : Metric.sphere (0 : ℂ) σJ ⊆ Metric.ball (0 : ℂ) R_disc :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hσ_lt_R)
  have hctc_congr : cauchyTaylorCoeff σJ (fun t => (1 + invOneAddTrunc F J z w u t)⁻¹) k =
      cauchyTaylorCoeff σJ
        (fun t => (invOneAddFormalPoly F J k z w u).eval t + t ^ (k + 1) * H_rem t) k := by
    unfold cauchyTaylorCoeff
    congr 1
    refine circleIntegral.integral_congr hσ_pos.le fun t ht => ?_
    dsimp only
    rw [hdecomp t (hsph_sub ht)]
  have hc_poly : ContinuousOn (fun t => (invOneAddFormalPoly F J k z w u).eval t)
      (Metric.sphere 0 σJ) := continuousOn_polynomial_eval _ _
  have hc_rem : ContinuousOn (fun t => t ^ (k + 1) * H_rem t) (Metric.sphere 0 σJ) :=
    (continuousOn_id.pow (k + 1)).mul (hH_an.continuousOn.mono hsph_sub)
  rw [hctc_congr, cauchyTaylorCoeff_add hσ_pos hc_poly hc_rem k,
    cauchyTaylorCoeff_polynomial_eval hσ_pos, hrem_zero, add_zero]
  unfold invOneAddFormalPoly
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  congr 1
  refine coeff_pow_congr_le (fun j hj => ?_) m k le_rfl
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · have hmem1 : j ∈ (Finset.range (k + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_range.mpr (by omega)⟩
    have hmem2 : j ∈ (Finset.range J).erase 0 :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_range.mpr (by omega)⟩
    rw [Finset.sum_ite_eq' _ j, Finset.sum_ite_eq' _ j]
    simp [hmem1, hmem2]

private lemma invOneAdd_gevrey {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (hF_0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ),
      ‖z‖ < F.formalRadius → w ∈ room → u ∈ Metric.ball F.center F.radius →
        ‖F.innerFormal 0 z w u‖ ≤ 1 / 3)
    (k : ℕ) (z : ℂ) (w : ComplexSpace a) (u : ℂ)
    (hz : ‖z‖ < F.formalRadius) (hw : w ∈ room) (hu : u ∈ Metric.ball F.center F.radius) :
    let G_gev : ℝ := max 3 (12 * Real.exp 2 * F.gevrey ^ 2)
    ‖(invOneAddFormalPoly F (k + 1) k z w u).coeff k‖ ≤
      G_gev ^ (k + 1) * (k.factorial : ℝ) := by
  intro G_gev
  set g := F.gevrey
  have hg1 : 1 ≤ g := F.one_le_gevrey
  have hg_pos : 0 < g := by linarith
  rw [invOneAdd_cauchy_id F hF_0 (Nat.lt_succ_self k) hz hw hu]
  set σ := 1 / (12 * g ^ 2 * ((k + 1 : ℕ) : ℝ))
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hsph_bd : ∀ t ∈ Metric.sphere (0 : ℂ) σ,
      ‖t⁻¹ ^ (k + 1) * (1 + invOneAddTrunc F (k + 1) z w u t)⁻¹‖ ≤ 3 / σ ^ (k + 1) := by
    intro t ht
    have htn : ‖t‖ = σ := by simpa [Metric.mem_sphere] using ht
    have ht_le : ‖t‖ ≤ 1 / (8 * g ^ 2 * ((k + 1 : ℕ) : ℝ)) := by
      rw [htn]; dsimp [σ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith [sq_pos_of_pos hg_pos]
    have hinv3 := (invOneAdd_PJ_disc F hF_0 (Nat.succ_pos k) hz hw hu ht_le).2.2.2
    rw [norm_mul, norm_pow, norm_inv, htn, inv_pow, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv3 (by positivity)
  have hcau : ‖cauchyTaylorCoeff σ (fun t => (1 + invOneAddTrunc F (k + 1) z w u t)⁻¹) k‖ ≤
      3 / σ ^ k := by
    unfold cauchyTaylorCoeff
    rw [norm_mul]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hint_bd := circleIntegral.norm_integral_le_of_norm_le_const hσ_pos.le hsph_bd
    rw [h2pi_norm]
    calc (2 * Real.pi)⁻¹ * ‖∮ t in C(0, σ), t⁻¹ ^ (k + 1) * (1 + invOneAddTrunc F (k + 1) z w u t)⁻¹‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * σ * (3 / σ ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = 3 / σ ^ k := by
          rw [pow_succ]
          field_simp [h2pi_pos.ne', hσ_pos.ne']
  have hσ_inv : 1 / σ ^ k = (12 * g ^ 2) ^ k * (((k : ℝ) + 1) ^ k) := by
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    dsimp [σ]
    rw [hk1_cast, one_div, one_div, inv_pow, inv_inv, mul_pow]
  have hexp_k := succ_pow_le_exp_mul_fact_local k
  have hexp_pow : Real.exp ((k : ℝ) + 1) ≤ (Real.exp 2) ^ k * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3_le : 3 * Real.exp 1 ≤ G_gev := by
    have he1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have hg2 : 1 ≤ g ^ 2 := by nlinarith [hg1]
    have h12 : 3 * Real.exp 1 ≤ 12 * Real.exp 2 * g ^ 2 := by
      nlinarith [Real.exp_pos 1, he1, hg2]
    exact h12.trans (le_max_right _ _)
  have h12e_le : 12 * Real.exp 2 * g ^ 2 ≤ G_gev := le_max_right _ _
  calc ‖cauchyTaylorCoeff σ (fun t => (1 + invOneAddTrunc F (k + 1) z w u t)⁻¹) k‖
      ≤ 3 * (1 / σ ^ k) := by rw [div_eq_mul_one_div] at hcau; exact hcau
    _ = 3 * ((12 * g ^ 2) ^ k * ((k : ℝ) + 1) ^ k) := by rw [hσ_inv]
    _ ≤ 3 * ((12 * g ^ 2) ^ k * (Real.exp ((k : ℝ) + 1) * (k.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_k (by positivity)) (by norm_num)
    _ ≤ 3 * ((12 * g ^ 2) ^ k * (((Real.exp 2) ^ k * Real.exp 1) * (k.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_pow (Nat.cast_nonneg _)) (by positivity))
          (by norm_num)
    _ = (3 * Real.exp 1) * (12 * Real.exp 2 * g ^ 2) ^ k * (k.factorial : ℝ) := by
        have hbase : (12 * Real.exp 2 * g ^ 2) ^ k = (12 * g ^ 2) ^ k * (Real.exp 2) ^ k := by
          rw [← mul_pow]; congr 1; ring
        rw [hbase]; ring
    _ ≤ G_gev * G_gev ^ k * (k.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_mul h3_le (pow_le_pow_left₀ (by positivity) h12e_le k)
          (by positivity) (by positivity)
    _ = G_gev ^ (k + 1) * (k.factorial : ℝ) := by rw [← pow_succ']

/-! ### 2. Parametric inner inverse `SlowChargeInnerParam.exists_inv_one_add` -/

/-- If a parametric inner family `F` satisfies `‖F.inner‖ ≤ 1 / 3` and `‖F.innerFormal 0‖ ≤ 1 / 3`
and is linked to `f`, then `(1 + F)⁻¹` extends to a `SlowChargeInnerParam` linked to `(1 + f)⁻¹`. -/
theorem SlowChargeInnerParam.exists_inv_one_add {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    (hr : additiveAChargeRadius d ≤ r) (hθ₀ : 2 ≤ θ₀)
    {room : Set (ComplexSpace a)} {upper : Bool} (_hroom : IsOpen room)
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (hF_in : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → u ∈ Metric.ball F.center F.radius →
        ‖F.inner R q z w u‖ ≤ 1 / 3)
    (hF_0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ),
      ‖z‖ < F.formalRadius → w ∈ room → u ∈ Metric.ball F.center F.radius →
        ‖F.innerFormal 0 z w u‖ ≤ 1 / 3)
    {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ} (hlink : SlowChargeInnerParamLink s₀ F f) :
    ∃ G : SlowChargeInnerParam d r θ₀ α₀ room upper,
      G.center = F.center ∧ G.radius = F.radius ∧ G.formalRadius = F.formalRadius ∧
      (∀ R q z w u, G.inner R q z w u = (1 + F.inner R q z w u)⁻¹) ∧
      SlowChargeInnerParamLink s₀ G (fun R q Q w u => (1 + f R q Q w u)⁻¹) := by
  let invIn : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ :=
    fun R q z w u => (1 + F.inner R q z w u)⁻¹
  let invForm : ℕ → ℂ → ComplexSpace a → ℂ → ℂ :=
    fun k z w u => (invOneAddFormalPoly F (k + 1) k z w u).coeff k
  have hr_pos : 0 < r := lt_of_lt_of_le (by unfold additiveAChargeRadius; positivity) hr
  -- 1. Analyticity of `invIn`:
  have han_in : ∀ R : ℝ, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a × ℂ => invIn R p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
        p.2.2.2 ∈ Metric.ball F.center F.radius} := by
    intro R p hp
    have hv : InnerValid θ₀ α₀ upper d r R p.1 p.2.1 :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩
    have hne := (invOneAdd_one_add_lo (hF_in R p.1 p.2.1 p.2.2.1 p.2.2.2 hv hp.2.2.2.1 hp.2.2.2.2.2)).2.1
    exact (analyticAt_const.add (F.inner_analytic R p hp)).inv hne
  -- 2. Anchor comparison for `invIn`:
  have hanc_in : ∃ c A' P' : ℝ, 0 < c ∧ 0 < A' ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ → u ∈ Metric.ball F.center F.radius →
          ‖invIn R q z w u - invIn R' q z w u‖ ≤ A' * (1 + R) ^ P' * Real.exp (-c * R) := by
    obtain ⟨c, A', P', hc, hA', hP', hFanc⟩ := F.inner_anchor
    refine ⟨c, 3 * A', P', hc, by positivity, hP',
      fun R R' q z w u h1 hRR' hR'2 hq hqR hz hw hcap hu => ?_⟩
    have hvR : InnerValid θ₀ α₀ upper d r R q z :=
      ⟨hq, hqR, hz, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (pow_nonneg (norm_nonneg z) d)) hcap⟩
    have hvR' : InnerValid θ₀ α₀ upper d r R' q z :=
      ⟨hq, lt_of_lt_of_le hqR (by linarith), hz, hcap⟩
    obtain ⟨_, hneR, hinvR⟩ := invOneAdd_one_add_lo (hF_in R q z w u hvR hw hu)
    obtain ⟨_, hneR', hinvR'⟩ := invOneAdd_one_add_lo (hF_in R' q z w u hvR' hw hu)
    have hsub_eq : invIn R q z w u - invIn R' q z w u =
        -(F.inner R q z w u - F.inner R' q z w u) *
          (1 + F.inner R q z w u)⁻¹ * (1 + F.inner R' q z w u)⁻¹ := by
      dsimp only [invIn]
      field_simp [hneR, hneR']
      ring
    rw [hsub_eq, norm_mul, norm_mul, norm_neg]
    calc ‖F.inner R q z w u - F.inner R' q z w u‖ *
          ‖(1 + F.inner R q z w u)⁻¹‖ * ‖(1 + F.inner R' q z w u)⁻¹‖
        ≤ (A' * (1 + R) ^ P' * Real.exp (-c * R)) * (3 / 2) * (3 / 2) :=
          mul_le_mul (mul_le_mul (hFanc R R' q z w u h1 hRR' hR'2 hq hqR hz hw hcap hu)
            hinvR (norm_nonneg _) (by positivity)) hinvR' (norm_nonneg _) (by positivity)
      _ ≤ 3 * A' * (1 + R) ^ P' * Real.exp (-c * R) := by
          have : 0 ≤ A' * (1 + R) ^ P' * Real.exp (-c * R) :=
            mul_nonneg (mul_nonneg hA'.le (Real.rpow_nonneg (by linarith) P')) (Real.exp_pos _).le
          nlinarith
  -- 3. Analyticity of `invForm k`:
  have han_form : ∀ k, AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace a × ℂ => invForm k p.1 p.2.1 p.2.2)
      (Metric.ball 0 F.formalRadius ×ˢ room ×ˢ Metric.ball F.center F.radius) := by
    intro k p hp
    have hz_lt : ‖p.1‖ < F.formalRadius := by simpa [Metric.mem_ball] using hp.1
    have hne0 := (invOneAdd_one_add_lo (hF_0 p.1 p.2.1 p.2.2 hz_lt hp.2.1 hp.2.2)).2.1
    have hc0_an : AnalyticAt ℂ
        (fun x : ℂ × ComplexSpace a × ℂ => (1 + F.innerFormal 0 x.1 x.2.1 x.2.2)⁻¹) p :=
      (analyticAt_const.add (F.innerFormal_analytic 0 p hp)).inv hne0
    let Qp : (ℂ × ComplexSpace a × ℂ) → Polynomial ℂ := fun x =>
      ∑ j ∈ (Finset.range (k + 1)).erase 0, Polynomial.monomial j (F.innerFormal j x.1 x.2.1 x.2.2)
    have hQp_coeff : ∀ j, AnalyticAt ℂ (fun x => (Qp x).coeff j) p := by
      intro j
      have heq_j : (fun x => (Qp x).coeff j) =
          fun x => if j ∈ (Finset.range (k + 1)).erase 0 then
            F.innerFormal j x.1 x.2.1 x.2.2 else 0 := by
        ext x
        simp only [Qp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
      rw [heq_j]
      split_ifs
      · exact F.innerFormal_analytic j p hp
      · exact analyticAt_const
    have hsum_eq : (fun x : ℂ × ComplexSpace a × ℂ => invForm k x.1 x.2.1 x.2.2) =
        fun x => ∑ m ∈ Finset.range (k + 1),
          ((1 + F.innerFormal 0 x.1 x.2.1 x.2.2)⁻¹ *
            (-(1 + F.innerFormal 0 x.1 x.2.1 x.2.2)⁻¹) ^ m) * ((Qp x) ^ m).coeff k := by
      ext x
      simp only [invForm, invOneAddFormalPoly, Qp, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul]
    rw [hsum_eq]
    exact Finset.analyticAt_fun_sum _ fun m _ =>
      (hc0_an.mul (hc0_an.neg.pow m)).mul (analyticAt_poly_pow_coeff hQp_coeff m k)
  -- 4. Gevrey bounds:
  set g := F.gevrey
  have hg_pos : 0 < g := lt_of_lt_of_le zero_lt_one F.one_le_gevrey
  set G_gev : ℝ := max 3 (12 * Real.exp 2 * g ^ 2)
  have hG_ge1 : 1 ≤ G_gev := le_trans (by norm_num) (le_max_left _ _)
  have hbd_in : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → u ∈ Metric.ball F.center F.radius →
      ‖invIn R q z w u‖ ≤ G_gev := by
    intro R q z w u hv hw hu
    have hinv := (invOneAdd_one_add_lo (hF_in R q z w u hv hw hu)).2.2
    exact hinv.trans (le_trans (by norm_num) (le_max_left _ _))
  have hbd_form : ∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a) (u : ℂ),
      ‖z‖ < F.formalRadius → w ∈ room → u ∈ Metric.ball F.center F.radius →
      ‖invForm k z w u‖ ≤ G_gev ^ (k + 1) * (k.factorial : ℝ) :=
    fun k z w u hz hw hu => invOneAdd_gevrey F hF_0 k z w u hz hw hu
  -- 5. Asymptotic remainder `inner_formal`:
  have hrem_form : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
        InnerValid θ₀ α₀ upper d r R q z → w ∈ room → u ∈ Metric.ball F.center F.radius →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖invIn R q z w u - ∑ k ∈ Finset.range J, invForm k z w u * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
    obtain ⟨pF, hpF_pos, hFrem⟩ := F.inner_formal
    let p₀ : ℝ := min pF (1 / (24 * g ^ 2))
    have hp₀_pos : 0 < p₀ := lt_min hpF_pos (by positivity)
    refine ⟨p₀, hp₀_pos, fun prop hprop hprop_le => ?_⟩
    obtain ⟨dF, cF, hdF, hcF, hF_est⟩ := hFrem prop hprop (hprop_le.trans (min_le_left _ _))
    let dc : ℝ := min dF (Real.log 2 * prop / 2)
    have hdc : 0 < dc := lt_min hdF (by positivity)
    refine ⟨dc, 5 * cF + 6, hdc, by positivity,
      fun R q z w u hv hw hu J hJ_lo hJ_hi => ?_⟩
    have hq_gt2 : 2 < ‖q‖ := lt_of_le_of_lt hθ₀ (hv.1.1.trans_le (Complex.re_le_norm q))
    have hq_pos : 0 < ‖q‖ := by linarith
    have hJ_pos_r : 0 < (J : ℝ) := by linarith [mul_pos hprop hq_pos]
    have hJ1 : 1 ≤ J := by
      by_contra hJ0
      have : J = 0 := by omega
      subst this
      simp at hJ_pos_r
    have hz_form : ‖z‖ < F.formalRadius := hv.2.2.1.trans (by linarith [F.formalRadius_gt])
    set σJ : ℝ := 1 / (12 * g ^ 2 * (J : ℝ))
    have hσ_pos : 0 < σJ := by dsimp [σJ]; positivity
    set R_disc : ℝ := 1 / (8 * g ^ 2 * (J : ℝ))
    have hσ_lt_R : σJ < R_disc := by
      dsimp [σJ, R_disc]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hg_pos]
    set s : ℂ := q⁻¹
    have hs_le_half : ‖s‖ ≤ σJ / 2 := by
      rw [norm_inv]
      have hprop_24 : prop ≤ 1 / (24 * g ^ 2) := hprop_le.trans (min_le_right _ _)
      have hJq : 24 * g ^ 2 * (J : ℝ) ≤ ‖q‖ := by
        have h1 : 24 * g ^ 2 * (J : ℝ) ≤ 24 * g ^ 2 * (prop * ‖q‖) :=
          mul_le_mul_of_nonneg_left hJ_hi (by positivity)
        have h2 : 24 * g ^ 2 * prop ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hprop_24 (by positivity : (0 : ℝ) ≤ 24 * g ^ 2)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith
      dsimp [σJ]
      have hden_pos : 0 < 24 * g ^ 2 * (J : ℝ) := by positivity
      calc (‖q‖)⁻¹ ≤ (24 * g ^ 2 * (J : ℝ))⁻¹ := inv_anti₀ hden_pos hJq
        _ = 1 / (12 * g ^ 2 * (J : ℝ)) / 2 := by field_simp; ring
    have hs_le_R : ‖s‖ ≤ R_disc := hs_le_half.trans (by linarith)
    obtain ⟨_, _, hne_PJ_s, hinv_PJ_s⟩ := invOneAdd_PJ_disc F hF_0 hJ1 hz_form hw hu hs_le_R
    obtain ⟨_, hne_Fin, hinv_Fin⟩ := invOneAdd_one_add_lo (hF_in R q z w u hv hw hu)
    have hdiff_A : ‖invIn R q z w u - (1 + invOneAddTrunc F J z w u s)⁻¹‖ ≤
        5 * cF * Real.exp (-(dF * ‖q‖)) := by
      have hsub_eq : invIn R q z w u - (1 + invOneAddTrunc F J z w u s)⁻¹ =
          -(F.inner R q z w u - invOneAddTrunc F J z w u s) *
            (1 + F.inner R q z w u)⁻¹ * (1 + invOneAddTrunc F J z w u s)⁻¹ := by
        dsimp only [invIn]
        field_simp [hne_Fin, hne_PJ_s]
        ring
      rw [hsub_eq, norm_mul, norm_mul, norm_neg]
      have hF_rem_s := hF_est R q z w u hv hw hu J hJ_lo hJ_hi
      calc ‖F.inner R q z w u - invOneAddTrunc F J z w u s‖ *
            ‖(1 + F.inner R q z w u)⁻¹‖ * ‖(1 + invOneAddTrunc F J z w u s)⁻¹‖
          ≤ (cF * Real.exp (-(dF * ‖q‖))) * (3 / 2) * 3 :=
            mul_le_mul (mul_le_mul hF_rem_s hinv_Fin (norm_nonneg _) (by positivity))
              hinv_PJ_s (norm_nonneg _) (by positivity)
        _ ≤ 5 * cF * Real.exp (-(dF * ‖q‖)) := by
            have : 0 ≤ cF * Real.exp (-(dF * ‖q‖)) := mul_nonneg hcF.le (Real.exp_pos _).le
            nlinarith
    let ψ : ℂ → ℂ := fun t => (1 + invOneAddTrunc F J z w u t)⁻¹
    have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 R_disc) := by
      intro t ht
      have ht_le : ‖t‖ ≤ R_disc := (by simpa [Metric.mem_ball] using ht : ‖t‖ < R_disc).le
      have hne_t := (invOneAdd_PJ_disc F hF_0 hJ1 hz_form hw hu ht_le).2.2.1
      have hPJ_an : AnalyticAt ℂ (fun x : ℂ => invOneAddTrunc F J z w u x) t := by
        unfold invOneAddTrunc
        exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_id.pow j)
      exact (analyticAt_const.add hPJ_an).inv hne_t
    have hs_ball : s ∈ Metric.ball (0 : ℂ) σJ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hc_ψ : ContinuousOn ψ (Metric.closedBall 0 σJ) :=
      hψ_an.continuousOn.mono (Metric.closedBall_subset_ball hσ_lt_R)
    have hd_ψ : ∀ t ∈ Metric.ball (0 : ℂ) σJ \ (∅ : Set ℂ), DifferentiableAt ℂ ψ t :=
      fun t ht => (hψ_an t (Metric.ball_subset_ball hσ_lt_R.le ht.1)).differentiableAt
    have hcau_s : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ t in C(0, σJ), (t - s)⁻¹ * ψ t) = ψ s := by
      have key := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := ∅) Set.countable_empty hs_ball hc_ψ hd_ψ
      simpa [smul_eq_mul] using key
    have hsum_id : ∑ k ∈ Finset.range J, invForm k z w u * s ^ k =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∑ k ∈ Finset.range J, ∮ t in C(0, σJ), s ^ k * (t⁻¹ ^ (k + 1) * ψ t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      dsimp only [invForm]
      rw [invOneAdd_cauchy_id F hF_0 (Finset.mem_range.mp hk) hz_form hw hu]
      unfold cauchyTaylorCoeff
      have hsmul : ∮ t in C(0, σJ), s ^ k * (t⁻¹ ^ (k + 1) * ψ t) =
          s ^ k * ∮ t in C(0, σJ), t⁻¹ ^ (k + 1) * ψ t := by
        simpa only [smul_eq_mul] using
          circleIntegral.integral_smul (s ^ k) (fun t => t⁻¹ ^ (k + 1) * ψ t) (0 : ℂ) σJ
      rw [hsmul]
      ring
    have hψ_cont_sph : ContinuousOn ψ (Metric.sphere 0 σJ) :=
      hc_ψ.mono Metric.sphere_subset_closedBall
    have hts_ne : ∀ t ∈ Metric.sphere (0 : ℂ) σJ, t - s ≠ 0 := by
      intro t ht
      have htn : ‖t‖ = σJ := by simpa [Metric.mem_sphere] using ht
      have hlo_ts : σJ / 2 ≤ ‖t - s‖ := by
        have := norm_sub_norm_le t s
        linarith
      exact norm_pos_iff.mp (by linarith)
    have ht_ne_sph : ∀ t ∈ Metric.sphere (0 : ℂ) σJ, t ≠ 0 := by
      intro t ht
      have htn : ‖t‖ = σJ := by simpa [Metric.mem_sphere] using ht
      exact norm_pos_iff.mp (by linarith)
    have hsum_int : ∀ m : ℕ,
        CircleIntegrable (fun t => ∑ k ∈ Finset.range m, s ^ k * (t⁻¹ ^ (k + 1) * ψ t)) 0 σJ ∧
        (∑ k ∈ Finset.range m, ∮ t in C(0, σJ), s ^ k * (t⁻¹ ^ (k + 1) * ψ t)) =
          ∮ t in C(0, σJ), ∑ k ∈ Finset.range m, s ^ k * (t⁻¹ ^ (k + 1) * ψ t) := by
      intro m
      induction m with
      | zero =>
          simp [circleIntegral]
      | succ m ih =>
          have hterm_cont : ContinuousOn (fun t : ℂ => s ^ m * (t⁻¹ ^ (m + 1) * ψ t))
              (Metric.sphere 0 σJ) :=
            continuousOn_const.mul (((continuousOn_id.inv₀ ht_ne_sph).pow (m + 1)).mul hψ_cont_sph)
          have hterm_int : CircleIntegrable (fun t => s ^ m * (t⁻¹ ^ (m + 1) * ψ t)) 0 σJ :=
            hterm_cont.circleIntegrable hσ_pos.le
          have hfun_eq : (fun t => ∑ k ∈ Finset.range (m + 1), s ^ k * (t⁻¹ ^ (k + 1) * ψ t)) =
              fun t => (∑ k ∈ Finset.range m, s ^ k * (t⁻¹ ^ (k + 1) * ψ t)) +
                s ^ m * (t⁻¹ ^ (m + 1) * ψ t) := by
            ext t
            exact Finset.sum_range_succ _ m
          refine ⟨?_, ?_⟩
          · rw [hfun_eq]
            exact ih.1.add hterm_int
          · rw [Finset.sum_range_succ, ih.2, hfun_eq,
              circleIntegral.integral_add ih.1 hterm_int]
    have hmain_int : CircleIntegrable (fun t => (t - s)⁻¹ * ψ t) 0 σJ :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hts_ne).mul hψ_cont_sph).circleIntegrable
        hσ_pos.le
    have htail_id : ψ s - ∑ k ∈ Finset.range J, invForm k z w u * s ^ k =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ t in C(0, σJ), ((s / t) ^ J * (t - s)⁻¹ * ψ t) := by
      rw [← hcau_s, hsum_id, (hsum_int J).2, ← mul_sub,
        ← circleIntegral.integral_sub hmain_int (hsum_int J).1]
      congr 1
      refine circleIntegral.integral_congr hσ_pos.le fun t ht => ?_
      have ht0 := ht_ne_sph t ht
      have hts0 := hts_ne t ht
      have hgeom := geom_sum_mul_neg (s / t) J
      have h1_sub : 1 - s / t = (t - s) / t := by
        field_simp [ht0]
      have hsum_st : (∑ k ∈ Finset.range J, s ^ k * (t⁻¹ ^ (k + 1) * ψ t)) =
          (∑ k ∈ Finset.range J, (s / t) ^ k) * (t⁻¹ * ψ t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow, pow_succ, div_eq_mul_inv, inv_pow]
        ring
      rw [hsum_st]
      have hker : (t - s)⁻¹ - (∑ k ∈ Finset.range J, (s / t) ^ k) * t⁻¹ =
          (s / t) ^ J * (t - s)⁻¹ := by
        rw [h1_sub] at hgeom
        field_simp [ht0, hts0] at hgeom ⊢
        linear_combination -hgeom
      calc (t - s)⁻¹ * ψ t - (∑ k ∈ Finset.range J, (s / t) ^ k) * (t⁻¹ * ψ t)
          = ((t - s)⁻¹ - (∑ k ∈ Finset.range J, (s / t) ^ k) * t⁻¹) * ψ t := by ring
        _ = (s / t) ^ J * (t - s)⁻¹ * ψ t := by rw [hker]
    have htail_sph_bd : ∀ t ∈ Metric.sphere (0 : ℂ) σJ,
        ‖(s / t) ^ J * (t - s)⁻¹ * ψ t‖ ≤ (6 / σJ) * (1 / 2 : ℝ) ^ J := by
      intro t ht
      have htn : ‖t‖ = σJ := by simpa [Metric.mem_sphere] using ht
      have ht_R : ‖t‖ ≤ R_disc := by rw [htn]; exact hσ_lt_R.le
      have hψ_bd := (invOneAdd_PJ_disc F hF_0 hJ1 hz_form hw hu ht_R).2.2.2
      have hst_bd : ‖s / t‖ ≤ 1 / 2 := by
        rw [norm_div, htn, div_le_iff₀ hσ_pos]
        linarith
      have hts_lo : σJ / 2 ≤ ‖t - s‖ := by
        have := norm_sub_norm_le t s
        linarith
      have hts_inv : ‖(t - s)⁻¹‖ ≤ 2 / σJ := by
        rw [norm_inv]
        calc (‖t - s‖)⁻¹ ≤ (σJ / 2)⁻¹ := inv_anti₀ (half_pos hσ_pos) hts_lo
          _ = 2 / σJ := by field_simp
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖s / t‖ ^ J * ‖(t - s)⁻¹‖ * ‖ψ t‖
          ≤ (1 / 2 : ℝ) ^ J * (2 / σJ) * 3 :=
            mul_le_mul
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hst_bd J) hts_inv
                (norm_nonneg _) (by positivity))
              hψ_bd (norm_nonneg _) (by positivity)
        _ = (6 / σJ) * (1 / 2 : ℝ) ^ J := by ring
    have hdiff_B : ‖ψ s - ∑ k ∈ Finset.range J, invForm k z w u * s ^ k‖ ≤
        6 * Real.exp (-(dc * ‖q‖)) := by
      rw [htail_id, norm_mul]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      have hint_bd := circleIntegral.norm_integral_le_of_norm_le_const hσ_pos.le htail_sph_bd
      have hhalf_pow : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(dc * ‖q‖)) := by
        have h12_exp : (1 / 2 : ℝ) ^ J = Real.exp (-(Real.log 2 * (J : ℝ))) := by
          have : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]
            norm_num
          rw [this, ← Real.exp_nat_mul]
          congr 1
          ring
        rw [h12_exp]
        apply Real.exp_le_exp.mpr
        have hdc_le : dc ≤ Real.log 2 * prop / 2 := min_le_right _ _
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith
      rw [h2pi_norm]
      calc (2 * Real.pi)⁻¹ * ‖∮ t in C(0, σJ), (s / t) ^ J * (t - s)⁻¹ * ψ t‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * σJ * ((6 / σJ) * (1 / 2 : ℝ) ^ J)) :=
            mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = 6 * (1 / 2 : ℝ) ^ J := by field_simp [h2pi_pos.ne', hσ_pos.ne']
        _ ≤ 6 * Real.exp (-(dc * ‖q‖)) := mul_le_mul_of_nonneg_left hhalf_pow (by norm_num)
    have hexp_dF : Real.exp (-(dF * ‖q‖)) ≤ Real.exp (-(dc * ‖q‖)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left dF (Real.log 2 * prop / 2)])
    calc ‖invIn R q z w u - ∑ k ∈ Finset.range J, invForm k z w u * s ^ k‖
        = ‖(invIn R q z w u - ψ s) + (ψ s - ∑ k ∈ Finset.range J, invForm k z w u * s ^ k)‖ := by
          congr 1; ring
      _ ≤ ‖invIn R q z w u - ψ s‖ + ‖ψ s - ∑ k ∈ Finset.range J, invForm k z w u * s ^ k‖ :=
          norm_add_le _ _
      _ ≤ 5 * cF * Real.exp (-(dF * ‖q‖)) + 6 * Real.exp (-(dc * ‖q‖)) :=
          add_le_add hdiff_A hdiff_B
      _ ≤ 5 * cF * Real.exp (-(dc * ‖q‖)) + 6 * Real.exp (-(dc * ‖q‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_dF (by positivity)) le_rfl
      _ = (5 * cF + 6) * Real.exp (-(dc * ‖q‖)) := by ring
  let G_inv : SlowChargeInnerParam d r θ₀ α₀ room upper :=
    { center := F.center
      radius := F.radius
      radius_pos := F.radius_pos
      inner := invIn
      innerFormal := invForm
      formalRadius := F.formalRadius
      formalRadius_gt := F.formalRadius_gt
      gevrey := G_gev
      one_le_gevrey := hG_ge1
      inner_analytic := han_in
      inner_bound := hbd_in
      inner_anchor := hanc_in
      innerFormal_analytic := han_form
      innerFormal_bound := hbd_form
      inner_formal := hrem_form }
  -- 6. Link `SlowChargeInnerParamLink s₀ G_inv (fun R q Q w u => (1 + f R q Q w u)⁻¹)`:
  obtain ⟨TF, dF, cF, hdF, hcF, hFlink⟩ := hlink
  let T_big : ℝ := 6 * cF / dF + 1
  refine ⟨G_inv, rfl, rfl, rfl, fun _ _ _ _ _ => rfl,
    ⟨max TF T_big, dF, 3 * cF, hdF, by positivity, fun q Q hqQ hQT w hw R hQR hRQ hqR u hu => ?_⟩⟩
  have hθ1 : (1 : ℝ) ≤ θ₀ := by linarith
  have hwide := Hilbert16.AdditiveA.chargeArguments_wide hd hθ1 upper hqQ hRQ
  have hζn : ‖chargeArguments d q Q‖ < 2 * additiveAChargeRadius d := by
    rw [Metric.mem_ball, dist_zero_right] at hwide
    exact hwide.1
  have hζ0 : ‖chargeArguments d q Q 0‖ < 2 * r := by
    have h0 : ‖chargeArguments d q Q 0‖ ≤ ‖chargeArguments d q Q‖ := norm_le_pi_norm _ 0
    linarith
  have hv : InnerValid θ₀ α₀ upper d r R q (chargeArguments d q Q 0) :=
    ⟨⟨hqQ.1, hqQ.2.2.2.1⟩, hqR, hζ0, hwide.2⟩
  set ζ0 := chargeArguments d q Q 0
  have hTF : TF < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQT
  have hTbig_lt : T_big < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQT
  have hFerr := hFlink q Q hqQ hTF w hw R hQR hRQ hqR u hu
  have hcF_small : cF * Real.exp (-(dF * ‖Q‖)) ≤ 1 / 6 := by
    have hden_pos : 0 < dF * T_big := by positivity
    have hexp_ge : dF * T_big ≤ Real.exp (dF * T_big) := by
      linarith [Real.add_one_le_exp (dF * T_big)]
    have hexp_inv : Real.exp (-(dF * T_big)) ≤ (dF * T_big)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hden_pos hexp_ge
    have hexp_Q : Real.exp (-(dF * ‖Q‖)) ≤ Real.exp (-(dF * T_big)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hstep1 : cF * Real.exp (-(dF * ‖Q‖)) ≤ cF / (dF * T_big) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hexp_Q.trans hexp_inv) hcF.le
    have h6 : 6 * cF < dF * T_big := by
      dsimp [T_big]
      have : dF * (6 * cF / dF + 1) = 6 * cF + dF := by field_simp [hdF.ne']
      linarith
    exact hstep1.trans ((div_le_div_iff₀ hden_pos (by norm_num)).mpr (by linarith))
  have hF_bd := hF_in R q ζ0 w u hv hw hu
  obtain ⟨_, hne_F, hinv_F⟩ := invOneAdd_one_add_lo hF_bd
  have hf_bd : ‖f R q Q w u‖ ≤ 1 / 2 := by
    calc ‖f R q Q w u‖
        = ‖(f R q Q w u - F.inner R q ζ0 w u) + F.inner R q ζ0 w u‖ := by congr 1; ring
      _ ≤ ‖f R q Q w u - F.inner R q ζ0 w u‖ + ‖F.inner R q ζ0 w u‖ := norm_add_le _ _
      _ ≤ 1 / 6 + 1 / 3 := add_le_add (hFerr.trans hcF_small) hF_bd
      _ = 1 / 2 := by norm_num
  have hlo_f : (1 / 2 : ℝ) ≤ ‖1 + f R q Q w u‖ := by
    have h1 : (1 : ℝ) = ‖(1 + f R q Q w u) - f R q Q w u‖ := by simp
    have h2 : ‖(1 + f R q Q w u) - f R q Q w u‖ ≤ ‖1 + f R q Q w u‖ + ‖f R q Q w u‖ :=
      norm_sub_le _ _
    linarith
  have hne_f : 1 + f R q Q w u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv_f : ‖(1 + f R q Q w u)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    calc (‖1 + f R q Q w u‖)⁻¹ ≤ ((1 / 2 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hlo_f
      _ = 2 := by norm_num
  have hsub_eq : (1 + f R q Q w u)⁻¹ - G_inv.inner R q ζ0 w u =
      -(f R q Q w u - F.inner R q ζ0 w u) *
        (1 + f R q Q w u)⁻¹ * (1 + F.inner R q ζ0 w u)⁻¹ := by
    change (1 + f R q Q w u)⁻¹ - (1 + F.inner R q ζ0 w u)⁻¹ = _
    field_simp [hne_f, hne_F]
    ring
  rw [hsub_eq, norm_mul, norm_mul, norm_neg]
  calc ‖f R q Q w u - F.inner R q ζ0 w u‖ *
        ‖(1 + f R q Q w u)⁻¹‖ * ‖(1 + F.inner R q ζ0 w u)⁻¹‖
      ≤ (cF * Real.exp (-(dF * ‖Q‖))) * 2 * (3 / 2) :=
        mul_le_mul (mul_le_mul hFerr hinv_f (norm_nonneg _) (by positivity))
          hinv_F (norm_nonneg _) (by positivity)
    _ = 3 * cF * Real.exp (-(dF * ‖Q‖)) := by ring

/-! ### 3. Inner state Taylor derivatives and reciprocal pure-left derivative -/

open Classical in
/-- Guarded actual fixed-right tail at the inner endpoint, analytic in the state on
`ball S.stateCenter (residualStateRadius A)` for ALL `(R, q, Q, w)`. -/
private def guardedInnerRightTail {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (A : AdditiveBSlowCoefficientLibrary T) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n' : Fin S.right.count → ℕ)
    (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) (u : ℂ) : ℂ :=
  if T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
      ‖(additiveBComplexBounded C w).2.2.1‖ < T.fastRadius ∧
      (∀ v ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A),
        passagePointB S q Q q (additiveBComplexBounded C w) v ∈
          additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
            upper ‖q‖ (16 * R))
  then T.rightTail true n' upper ‖q‖ (16 * R)
      (passagePointB S q Q q (additiveBComplexBounded C w) u)
      (additiveBComplexBounded C w).2.2.1
  else 0

private lemma guardedInnerRightTail_analytic {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (A : AdditiveBSlowCoefficientLibrary T)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (upper : Bool) (n' : Fin S.right.count → ℕ) (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) :
    AnalyticOnNhd ℂ (guardedInnerRightTail T A C upper n' R q Q w)
      (Metric.ball (S.stateCenter : ℂ) (residualStateRadius A)) := by
  classical
  by_cases hcond : T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
      ‖(additiveBComplexBounded C w).2.2.1‖ < T.fastRadius ∧
      (∀ v ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A),
        passagePointB S q Q q (additiveBComplexBounded C w) v ∈
          additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
            upper ‖q‖ (16 * R))
  · have hfn : guardedInnerRightTail T A C upper n' R q Q w =
        fun u => T.rightTail true n' upper ‖q‖ (16 * R)
          (passagePointB S q Q q (additiveBComplexBounded C w) u)
          (additiveBComplexBounded C w).2.2.1 := by
      ext u; unfold guardedInnerRightTail
      split_ifs with h
      · rfl
      · exact absurd hcond h
    rw [hfn]
    intro u hu
    have hpt : AnalyticAt ℂ
        (fun v : ℂ => (passagePointB S q Q q (additiveBComplexBounded C w) v,
          (additiveBComplexBounded C w).2.2.1)) u := by
      unfold passagePointB
      exact (analyticAt_const.prod analyticAt_id).prod analyticAt_const
    exact (T.right_tail_analytic true n' upper ‖q‖ (16 * R) hcond.1 hcond.2.1
      _ ⟨hcond.2.2.2 u hu, hcond.2.2.1⟩).comp hpt
  · have hfn : guardedInnerRightTail T A C upper n' R q Q w = fun _ => 0 := by
      ext u; unfold guardedInnerRightTail
      split_ifs with h
      · exact absurd h hcond
      · rfl
    rw [hfn]
    exact analyticOnNhd_const

/-- Every state Taylor derivative of `T.rightTail true n'` at `u_dummy 0 0` is atomic. -/
theorem isAtomic_inner_rightTail_deriv
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool)
    (n' : Fin S.right.count → ℕ) (l : ℕ)
    (h_H0 : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (I_H0 : SlowChargeInner (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
      (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc)
      (additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) upper)
    (hI_in : ∀ R q z w,
      InnerValid (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper
        (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S)) R q z →
      w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖I_H0.inner R q z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    (hI_0 : ∀ z w, ‖z‖ < I_H0.formalRadius →
      w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖I_H0.innerFormal 0 z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    (hI_link : SlowChargeInnerLink (additiveBChargeSlope0 S Pc) I_H0 h_H0) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      iteratedDeriv l (fun v => T.rightTail true n' upper ‖q‖ (16 * R)
        (passagePointB S q Q q (additiveBComplexBounded C w) v)
        (additiveBComplexBounded C w).2.2.1) (h_H0 R q Q w) / (l.factorial : ℂ)) := by
  intro d r θ₀ s₀ α₀ room
  classical
  obtain ⟨G, hGc, hGr, _, _, _, hG⟩ := exists_residualInnerParam P hc' hcc Pc C upper true n'
  obtain ⟨_, _, _, T₀, hact⟩ := residualPureLeft_small P hc' hcc Pc C upper
  obtain ⟨_, hres_ord, _, _, _, _, _⟩ := commonRadii_bounds P
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ₀ : 2 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hθ₀₁ : 1 ≤ θ₀ := by linarith
  have hroom : IsOpen room := additiveBChargeRoom_isOpen C _ _ _
  have hres_lt_T : residualStateRadius A < T.stateRadius := by
    unfold residualStateRadius
    linarith [(lt_min_iff.mp A.formal.ordinaryRoom).2, A.formal.ordinaryRadius_positive]
  have hcond_wide : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
      ‖(additiveBComplexBounded C w).2.2.1‖ < T.fastRadius ∧
      (∀ v ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A),
        passagePointB S q Q q (additiveBComplexBounded C w) v ∈
          additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
            upper ‖q‖ (16 * R)) := by
    intro q Q hqQ hT w hw R hR1 hR2 hqR
    obtain ⟨hthr, h4qR, he, hpt⟩ := hact q Q hqQ hT w hw R hR1 hR2 hqR
    refine ⟨hthr, h4qR, he, fun v hv => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hv
    exact (hpt v (hv.trans hres_lt_T)).1
  have hG_safe : SlowChargeInnerParamLink s₀ G (guardedInnerRightTail T A C upper n') := by
    obtain ⟨TG, dG, cG, hdG, hcG, hGlink⟩ := hG
    refine ⟨max TG T₀, dG, cG, hdG, hcG, fun q Q hqQ hT w hw R hR1 hR2 hqR u hu => ?_⟩
    have hc := hcond_wide q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR1 hR2 hqR
    have heq : guardedInnerRightTail T A C upper n' R q Q w u =
        T.rightTail true n' upper ‖q‖ (16 * R)
          (passagePointB S q Q q (additiveBComplexBounded C w) u)
          (additiveBComplexBounded C w).2.2.1 := by
      unfold guardedInnerRightTail
      split_ifs with h
      · rfl
      · exact absurd hc h
    rw [heq]
    exact hGlink q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR u hu
  have hg_safe : ∀ R q Q w, AnalyticOnNhd ℂ (guardedInnerRightTail T A C upper n' R q Q w)
      (Metric.ball G.center G.radius) := by
    intro R q Q w
    rw [hGc, hGr]
    exact guardedInnerRightTail_analytic T A C upper n' R q Q w
  obtain ⟨G', hG'c, hG'r, _, _, hG'link⟩ :=
    SlowChargeInnerParam.exists_deriv hd hr hθ₀₁ hroom G l hG_safe hg_safe
  have hmem : ∀ R q z w, InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖I_H0.inner R q z w - G'.center‖ ≤ G'.radius / 2 := by
    intro R q z w hv hw
    rw [hG'c, hGc, hG'r, hGr]
    have := hI_in R q z w hv hw
    linarith [P.ordinaryRadius_positive]
  have hmem0 : ∀ z w, ‖z‖ < min G'.formalRadius I_H0.formalRadius → w ∈ room →
      ‖I_H0.innerFormal 0 z w - G'.center‖ ≤ G'.radius / 2 := by
    intro z w hz hw
    rw [hG'c, hGc, hG'r, hGr]
    have := hI_0 z w (lt_of_lt_of_le hz (min_le_right _ _)) hw
    linarith [P.ordinaryRadius_positive]
  obtain ⟨I_comp, _, hcomp_link⟩ :=
    SlowChargeInnerParam.exists_comp hd hr hθ₀ hroom G' I_H0 hmem hmem0 hG'link hI_link
  have hat_guarded : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      ((l.factorial : ℂ))⁻¹ *
        iteratedDeriv l (fun v => guardedInnerRightTail T A C upper n' R q Q w v) (h_H0 R q Q w)) :=
    isAtomic_const_mul hd hr hθ₀₁ ((l.factorial : ℂ))⁻¹ (isAtomic_ofInner hr_pos I_comp hcomp_link)
  refine isAtomic_congr hat_guarded T₀ ?_
  intro q Q hqQ hT w hw R hR1 hR2 hqR
  have hc := hcond_wide q Q hqQ hT w hw R hR1 hR2 hqR
  have hfn : (fun v => guardedInnerRightTail T A C upper n' R q Q w v) =
      (fun v => T.rightTail true n' upper ‖q‖ (16 * R)
        (passagePointB S q Q q (additiveBComplexBounded C w) v)
        (additiveBComplexBounded C w).2.2.1) := by
    ext v; unfold guardedInnerRightTail
    split_ifs with h
    · rfl
    · exact absurd hc h
  rw [hfn, div_eq_inv_mul]

private def restrictFormalRadius {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (F : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (rF : ℝ) (hrF : 4 * r < rF) (hle : rF ≤ F.formalRadius) :
    SlowChargeInnerParam d r θ₀ α₀ room upper where
  center := F.center
  radius := F.radius
  radius_pos := F.radius_pos
  inner := F.inner
  innerFormal := F.innerFormal
  formalRadius := rF
  formalRadius_gt := hrF
  gevrey := F.gevrey
  one_le_gevrey := F.one_le_gevrey
  inner_analytic := F.inner_analytic
  inner_bound := F.inner_bound
  inner_anchor := F.inner_anchor
  innerFormal_analytic := fun k => (F.innerFormal_analytic k).mono
    (Set.prod_mono (Metric.ball_subset_ball hle) Subset.rfl)
  innerFormal_bound := fun k z w u hz hw hu =>
    F.innerFormal_bound k z w u (lt_of_lt_of_le hz hle) hw hu
  inner_formal := F.inner_formal

/-- The reciprocal `(1 + ∂_v τ_0 (u_dummy 0 0))⁻¹` is atomic on the wide clock room. -/
theorem isAtomic_inv_one_add_pureLeftDeriv
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (h_H0 : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (I_H0 : SlowChargeInner (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
      (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc)
      (additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) upper)
    (hI_in : ∀ R q z w,
      InnerValid (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper
        (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S)) R q z →
      w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖I_H0.inner R q z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    (hI_0 : ∀ z w, ‖z‖ < I_H0.formalRadius →
      w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖I_H0.innerFormal 0 z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    (hI_link : SlowChargeInnerLink (additiveBChargeSlope0 S Pc) I_H0 h_H0)
    (T_H0 : ℝ)
    (h_H0_state : ∀ q Q : ℂ,
      (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
        (additiveBChargeAngle0 Pc) upper → T_H0 < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖h_H0 R q Q w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (1 + stateTaylorCoeff (innerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
        (h_H0 R q Q w) 0 1)⁻¹) := by
  intro d r θ₀ s₀ α₀ room
  classical
  obtain ⟨G, hGc, hGr, hGf, hGi, hGF, hG⟩ := exists_residualInnerParam P hc' hcc Pc C upper true 0
  obtain ⟨hsm, hsm0, _, T₀, hact⟩ := residualPureLeft_small P hc' hcc Pc C upper
  obtain ⟨_, hres_ord, _, _, _, _, _⟩ := commonRadii_bounds P
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ₀ : 2 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hroom : IsOpen room := additiveBChargeRoom_isOpen C _ _ _
  have hres_pos : 0 < residualStateRadius A := by linarith [P.ordinaryRadius_positive]
  have hres_lt_T : residualStateRadius A < T.stateRadius := by
    unfold residualStateRadius
    linarith [(lt_min_iff.mp A.formal.ordinaryRoom).2, A.formal.ordinaryRadius_positive]
  have hcond_wide : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
      ‖(additiveBComplexBounded C w).2.2.1‖ < T.fastRadius ∧
      (∀ v ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A),
        passagePointB S q Q q (additiveBComplexBounded C w) v ∈
          additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
            upper ‖q‖ (16 * R)) := by
    intro q Q hqQ hT w hw R hR1 hR2 hqR
    obtain ⟨hthr, h4qR, he, hpt⟩ := hact q Q hqQ hT w hw R hR1 hR2 hqR
    refine ⟨hthr, h4qR, he, fun v hv => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hv
    exact (hpt v (hv.trans hres_lt_T)).1
  have hG_safe : SlowChargeInnerParamLink s₀ G (guardedInnerRightTail T A C upper 0) := by
    obtain ⟨TG, dG, cG, hdG, hcG, hGlink⟩ := hG
    refine ⟨max TG T₀, dG, cG, hdG, hcG, fun q Q hqQ hT w hw R hR1 hR2 hqR u hu => ?_⟩
    have hc := hcond_wide q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR1 hR2 hqR
    have heq : guardedInnerRightTail T A C upper 0 R q Q w u =
        T.rightTail true 0 upper ‖q‖ (16 * R)
          (passagePointB S q Q q (additiveBComplexBounded C w) u)
          (additiveBComplexBounded C w).2.2.1 := by
      unfold guardedInnerRightTail
      split_ifs with h
      · rfl
      · exact absurd hc h
    rw [heq]
    exact hGlink q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR u hu
  have hg_safe : ∀ R q Q w, AnalyticOnNhd ℂ (guardedInnerRightTail T A C upper 0 R q Q w)
      (Metric.ball G.center G.radius) := by
    intro R q Q w
    rw [hGc, hGr]
    exact guardedInnerRightTail_analytic T A C upper 0 R q Q w
  obtain ⟨G1, hG1c, hG1r, hG1i, hG1F, hG1link⟩ :=
    SlowChargeInnerParam.exists_deriv hd hr (by linarith) hroom G 1 hG_safe hg_safe
  have hρ4_pos : 0 < residualStateRadius A / 4 := by linarith
  have hρ4_le : residualStateRadius A / 4 ≤ G1.radius := by rw [hG1r, hGr]; linarith
  let Gd0 := G1.restrictRadius (residualStateRadius A / 4) hρ4_pos hρ4_le
  have hrF_gt : 4 * r < min Gd0.formalRadius (8 * r) :=
    lt_min Gd0.formalRadius_gt (by linarith)
  let Gd := restrictFormalRadius Gd0 (min Gd0.formalRadius (8 * r)) hrF_gt (min_le_left _ _)
  have hGd_link : SlowChargeInnerParamLink s₀ Gd (fun R q Q w u =>
      iteratedDeriv 1 (fun v => guardedInnerRightTail T A C upper 0 R q Q w v) u) :=
    G1.link_restrictRadius (residualStateRadius A / 4) hρ4_pos hρ4_le hG1link
  have hGd_in_bd : ∀ R q z w u, InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball Gd.center Gd.radius → ‖Gd.inner R q z w u‖ ≤ 1 / 3 := by
    intro R q z w u hv hw hu
    change ‖G1.inner R q z w u‖ ≤ 1 / 3
    rw [hG1i, iteratedDeriv_one]
    have hu_lt : ‖u - (S.stateCenter : ℂ)‖ < residualStateRadius A / 4 := by
      have hu' : ‖u - G1.center‖ < residualStateRadius A / 4 := by
        simpa [Gd, Gd0, restrictFormalRadius, SlowChargeInnerParam.restrictRadius,
          Metric.mem_ball, dist_eq_norm] using hu
      rwa [hG1c, hGc] at hu'
    set ρ := residualStateRadius A
    have hdiff : DifferentiableOn ℂ (fun v => G.inner R q z w v) (Metric.ball (S.stateCenter : ℂ) ρ) := by
      intro v hvb
      have hvb' : v ∈ Metric.ball G.center G.radius := by rwa [hGc, hGr]
      have hdom : (q, z, w, v) ∈ {p : ℂ × ℂ × ComplexSpace a × ℂ |
          p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
          p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
          p.2.2.2 ∈ Metric.ball G.center G.radius} :=
        ⟨hv.1, hv.2.1, hv.2.2.1, hw, hv.2.2.2, hvb'⟩
      exact ((G.inner_analytic R (q, z, w, v) hdom).comp (f := fun x : ℂ => (q, z, w, x))
        (analyticAt_const.prod (analyticAt_const.prod
          (analyticAt_const.prod analyticAt_id)))).differentiableAt.differentiableWithinAt
    have hr58 : 0 < 5 * ρ / 8 := by linarith
    have hcl_sub : Metric.closedBall u (5 * ρ / 8) ⊆ Metric.ball (S.stateCenter : ℂ) ρ := by
      intro v hv_cl
      rw [Metric.mem_closedBall, dist_eq_norm] at hv_cl
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖v - (S.stateCenter : ℂ)‖
          = ‖(v - u) + (u - (S.stateCenter : ℂ))‖ := by congr 1; abel
        _ ≤ ‖v - u‖ + ‖u - (S.stateCenter : ℂ)‖ := norm_add_le _ _
        _ < 5 * ρ / 8 + ρ / 4 := by linarith
        _ < ρ := by linarith
    have hcl_ball : closure (Metric.ball u (5 * ρ / 8)) ⊆ Metric.ball (S.stateCenter : ℂ) ρ :=
      Metric.closure_ball_subset_closedBall.trans hcl_sub
    have hsph : ∀ v ∈ Metric.sphere u (5 * ρ / 8), ‖G.inner R q z w v‖ ≤ ρ / 8 := by
      intro v hv_s
      rw [hGi]
      exact hsm R q z w v hv hw (hcl_sub (Metric.sphere_subset_closedBall hv_s))
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr58
      ((hdiff.mono hcl_ball).diffContOnCl) hsph
    calc ‖deriv (fun v => G.inner R q z w v) u‖ ≤ (ρ / 8) / (5 * ρ / 8) := hcau
      _ = 1 / 5 := by field_simp [hres_pos.ne']
      _ ≤ 1 / 3 := by norm_num
  have hGd_0_bd : ∀ z w u, ‖z‖ < Gd.formalRadius → w ∈ room →
      u ∈ Metric.ball Gd.center Gd.radius → ‖Gd.innerFormal 0 z w u‖ ≤ 1 / 3 := by
    intro z w u hz hw hu
    change ‖G1.innerFormal 0 z w u‖ ≤ 1 / 3
    rw [hG1F, iteratedDeriv_one]
    have hz_8r : ‖z‖ < 8 * r := lt_of_lt_of_le hz (min_le_right _ _)
    have hz_G : ‖z‖ < G.formalRadius := by rwa [hGf]
    have hu_lt : ‖u - (S.stateCenter : ℂ)‖ < residualStateRadius A / 4 := by
      have hu' : ‖u - G1.center‖ < residualStateRadius A / 4 := by
        simpa [Gd, Gd0, restrictFormalRadius, SlowChargeInnerParam.restrictRadius,
          Metric.mem_ball, dist_eq_norm] using hu
      rwa [hG1c, hGc] at hu'
    set ρ := residualStateRadius A
    have hdiff : DifferentiableOn ℂ (fun v => G.innerFormal 0 z w v)
        (Metric.ball (S.stateCenter : ℂ) ρ) := by
      intro v hvb
      have hvb' : v ∈ Metric.ball G.center G.radius := by rwa [hGc, hGr]
      have hz_ball : z ∈ Metric.ball (0 : ℂ) G.formalRadius := by
        simpa [Metric.mem_ball] using hz_G
      exact ((G.innerFormal_analytic 0 (z, w, v) ⟨hz_ball, hw, hvb'⟩).comp
        (f := fun x : ℂ => (z, w, x))
        (analyticAt_const.prod
          (analyticAt_const.prod analyticAt_id))).differentiableAt.differentiableWithinAt
    have hr58 : 0 < 5 * ρ / 8 := by linarith
    have hcl_sub : Metric.closedBall u (5 * ρ / 8) ⊆ Metric.ball (S.stateCenter : ℂ) ρ := by
      intro v hv_cl
      rw [Metric.mem_closedBall, dist_eq_norm] at hv_cl
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖v - (S.stateCenter : ℂ)‖
          = ‖(v - u) + (u - (S.stateCenter : ℂ))‖ := by congr 1; abel
        _ ≤ ‖v - u‖ + ‖u - (S.stateCenter : ℂ)‖ := norm_add_le _ _
        _ < 5 * ρ / 8 + ρ / 4 := by linarith
        _ < ρ := by linarith
    have hcl_ball : closure (Metric.ball u (5 * ρ / 8)) ⊆ Metric.ball (S.stateCenter : ℂ) ρ :=
      Metric.closure_ball_subset_closedBall.trans hcl_sub
    have hsph : ∀ v ∈ Metric.sphere u (5 * ρ / 8), ‖G.innerFormal 0 z w v‖ ≤ ρ / 8 := by
      intro v hv_s
      rw [hGF]
      exact hsm0 z w v hz_8r hw (hcl_sub (Metric.sphere_subset_closedBall hv_s))
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr58
      ((hdiff.mono hcl_ball).diffContOnCl) hsph
    calc ‖deriv (fun v => G.innerFormal 0 z w v) u‖ ≤ (ρ / 8) / (5 * ρ / 8) := hcau
      _ = 1 / 5 := by field_simp [hres_pos.ne']
      _ ≤ 1 / 3 := by norm_num
  obtain ⟨F_inv, hFinv_c, hFinv_r, _, _, hFinv_link⟩ :=
    SlowChargeInnerParam.exists_inv_one_add hd hr hθ₀ hroom Gd hGd_in_bd hGd_0_bd hGd_link
  have hmem : ∀ R q z w, InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖I_H0.inner R q z w - F_inv.center‖ ≤ F_inv.radius / 2 := by
    intro R q z w hv hw
    rw [hFinv_c]
    change ‖I_H0.inner R q z w - G1.center‖ ≤ F_inv.radius / 2
    rw [hG1c, hGc, hFinv_r]
    change ‖I_H0.inner R q z w - (S.stateCenter : ℂ)‖ ≤ (residualStateRadius A / 4) / 2
    have := hI_in R q z w hv hw
    linarith [P.ordinaryRadius_positive]
  have hmem0 : ∀ z w, ‖z‖ < min F_inv.formalRadius I_H0.formalRadius → w ∈ room →
      ‖I_H0.innerFormal 0 z w - F_inv.center‖ ≤ F_inv.radius / 2 := by
    intro z w hz hw
    rw [hFinv_c]
    change ‖I_H0.innerFormal 0 z w - G1.center‖ ≤ F_inv.radius / 2
    rw [hG1c, hGc, hFinv_r]
    change ‖I_H0.innerFormal 0 z w - (S.stateCenter : ℂ)‖ ≤ (residualStateRadius A / 4) / 2
    have := hI_0 z w (lt_of_lt_of_le hz (min_le_right _ _)) hw
    linarith [P.ordinaryRadius_positive]
  obtain ⟨I_inv, _, hIinv_link⟩ :=
    SlowChargeInnerParam.exists_comp hd hr hθ₀ hroom F_inv I_H0 hmem hmem0 hFinv_link hI_link
  have hat_guarded : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (1 + iteratedDeriv 1 (fun v => guardedInnerRightTail T A C upper 0 R q Q w v)
        (h_H0 R q Q w))⁻¹) :=
    isAtomic_ofInner hr_pos I_inv hIinv_link
  refine isAtomic_congr hat_guarded (max T₀ T_H0) ?_
  intro q Q hqQ hT w hw R hR1 hR2 hqR
  set y := additiveBComplexBounded C w
  have hc := hcond_wide q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR
  have hH_st := h_H0_state q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR1 hR2 hqR
  have hH_ball : h_H0 R q Q w ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [P.ordinaryRadius_positive]
  have hdom_nhd : ∀ᶠ v in nhds (h_H0 R q Q w),
      passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hH_ball) fun v hv => hc.2.2.2 v hv
  have hprof_ball := innerRightProfilesB_ball_lt P hc' hcc Pc upper n hqQ hw
  have hst0 := stateTaylorCoeff_innerChargeCoeff_eq T n upper hc.1 hc.2.1 hdom_nhd
    hc.2.2.1 hprof_ball (Nat.zero_le n) 1
  have hfilter0 : (dummyRightIndices S n).filter (fun n' => (∑ i, S.right.weight i * n' i) = 0) =
      {0} := by
    ext n'
    rw [Finset.mem_filter, Finset.mem_singleton, mem_dummyRightIndices_iff]
    constructor
    · rintro ⟨_, h0⟩
      funext i
      have hi : n' i ≤ ∑ l, S.right.weight l * n' l := by
        calc n' i = 1 * n' i := (one_mul _).symm
          _ ≤ S.right.weight i * n' i := Nat.mul_le_mul_right _ (S.right.positive i)
          _ ≤ ∑ l, S.right.weight l * n' l :=
              Finset.single_le_sum (f := fun l => S.right.weight l * n' l)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (hi.trans h0.le)
    · rintro rfl
      simp
  have hmon0 : fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) 0 = 1 := by
    unfold fastMonomial; simp
  rw [hfilter0, Finset.sum_singleton, hmon0, mul_one, Nat.factorial_one, Nat.cast_one, div_one] at hst0
  have hfn : (fun v => guardedInnerRightTail T A C upper 0 R q Q w v) =
      (fun v => T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y v) y.2.2.1) := by
    ext v; dsimp only [y]; unfold guardedInnerRightTail
    split_ifs with h
    · rfl
    · exact absurd hc h
  rw [hst0, hfn]

/-! ### 4. Inner right-profile monomials and `stateTaylorCoeff (innerChargeCoeff ...)` -/

theorem chargePower_pow_nat (d : ℕ) (a : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ∀ m : ℕ, (chargePower d a z) ^ m = chargePower d (a * (m : ℤ)) z
  | 0 => by simp [chargePower_zero_exp]
  | m + 1 => by
      rw [pow_succ, chargePower_pow_nat d a hz m, ← chargePower_add_exp d _ _ hz]
      congr 1
      push_cast
      ring

/-- Expansion of `fastMonomial (innerRightProfilesB S q Q d 1) n'` into a `chargePrefactor`
times `fastMonomial d n'`. -/
theorem fastMonomial_innerRightProfilesB_one_eq (S : AdditiveBSpec)
    {q Q : ℂ} (hq : q ≠ 0) (hQ : Q ≠ 0) (d_amp : ComplexSpace S.right.count)
    (n' : Fin S.right.count → ℕ) :
    let d := additiveBDenominator S
    let a_pow : ℤ := ∑ i : Fin S.right.count, ratDenomNum (S.rightPower i) d * (n' i : ℤ)
    fastMonomial (innerRightProfilesB S q Q d_amp 1) n' =
      chargePrefactor d (a_pow, -a_pow, 0, 0) q Q * fastMonomial d_amp n' := by
  intro d a_pow
  have hd_pos : 0 < d := additiveBDenominator_pos S
  unfold fastMonomial innerRightProfilesB
  simp only [one_pow, mul_one, mul_pow, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  have hprod_eq : (∏ i : Fin S.right.count,
      Complex.exp (((S.rightPower i : ℚ) : ℂ) * (Complex.log q - Complex.log Q)) ^ n' i) =
      ∏ i : Fin S.right.count,
        chargePrefactor d (ratDenomNum (S.rightPower i) d * (n' i : ℤ),
          -(ratDenomNum (S.rightPower i) d * (n' i : ℤ)), 0, 0) q Q := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdvd_i : (S.rightPower i).den ∣ d := additiveBDenominator_dvd_right S i
    set ai : ℤ := ratDenomNum (S.rightPower i) d
    have hbase : Complex.exp (((S.rightPower i : ℚ) : ℂ) * (Complex.log q - Complex.log Q)) =
        chargePower d ai q * chargePower d (-ai) Q := by
      rw [sub_eq_add_neg, mul_add, mul_neg, Complex.exp_add, Complex.exp_neg,
        exp_rat_mul_log_eq_chargePower hd_pos hdvd_i hq,
        exp_rat_mul_log_eq_chargePower hd_pos hdvd_i hQ,
        ← chargePower_neg_exp d ai hQ]
    rw [hbase, mul_pow, chargePower_pow_nat d ai hq (n' i),
      chargePower_pow_nat d (-ai) hQ (n' i), neg_mul]
    unfold chargePrefactor
    simp
  rw [hprod_eq]
  have hfold : ∀ (s : Finset (Fin S.right.count)),
      (∏ i ∈ s, chargePrefactor d (ratDenomNum (S.rightPower i) d * (n' i : ℤ),
        -(ratDenomNum (S.rightPower i) d * (n' i : ℤ)), 0, 0) q Q) =
      chargePrefactor d (∑ i ∈ s, ratDenomNum (S.rightPower i) d * (n' i : ℤ),
        -(∑ i ∈ s, ratDenomNum (S.rightPower i) d * (n' i : ℤ)), 0, 0) q Q := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp [chargePrefactor_zero_eq_one]
    · intro i₀ s hi₀ ih
      rw [Finset.prod_insert hi₀, ih, chargePrefactor_mul d _ _ hq hQ,
        Finset.sum_insert hi₀]
      congr 1
      ext <;> (simp; try ring)
  exact hfold Finset.univ

/-- Every `stateTaylorCoeff (innerChargeCoeff T n upper R q Q y) (u 0 0) j l` for `j ≤ n` is atomic. -/
theorem isAtomic_stateTaylorCoeff_innerChargeCoeff
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (h_H0 : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (I_H0 : SlowChargeInner (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
      (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc)
      (additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) upper)
    (hI_in : ∀ R q z w,
      InnerValid (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper
        (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S)) R q z →
      w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖I_H0.inner R q z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    (hI_0 : ∀ z w, ‖z‖ < I_H0.formalRadius →
      w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) →
      ‖I_H0.innerFormal 0 z w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    (hI_link : SlowChargeInnerLink (additiveBChargeSlope0 S Pc) I_H0 h_H0)
    (T_H0 : ℝ)
    (h_H0_state : ∀ q Q : ℂ,
      (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
        (additiveBChargeAngle0 Pc) upper → T_H0 < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖h_H0 R q Q w - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 8)
    {j : ℕ} (hj : j ≤ n) (l : ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      stateTaylorCoeff (innerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
        (h_H0 R q Q w) j l) := by
  intro d r θ₀ s₀ α₀ room
  obtain ⟨_, _, _, T₀, hact⟩ := residualPureLeft_small P hc' hcc Pc C upper
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ₀₁ : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  set S_idx := (dummyRightIndices S n).filter (fun n' => (∑ i, S.right.weight i * n' i) = j)
  have hat_sum : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      ∑ n' ∈ S_idx,
        (iteratedDeriv l (fun v => T.rightTail true n' upper ‖q‖ (16 * R)
            (passagePointB S q Q q (additiveBComplexBounded C w) v)
            (additiveBComplexBounded C w).2.2.1) (h_H0 R q Q w) / (l.factorial : ℂ)) *
          (chargePrefactor d (∑ i, ratDenomNum (S.rightPower i) d * (n' i : ℤ),
              -(∑ i, ratDenomNum (S.rightPower i) d * (n' i : ℤ)), 0, 0) q Q *
            fastMonomial (additiveBComplexBounded C w).2.2.2.1 n')) := by
    refine isAtomic_finset_sum S_idx _ fun n' _ => ?_
    have h1 := isAtomic_inner_rightTail_deriv P hc' hcc Pc C upper n' l h_H0 I_H0
      hI_in hI_0 hI_link
    have hB := additiveBComplexBounded_analyticOnNhd C Set.univ
    have hmon_an : AnalyticOnNhd ℂ
        (fun w : ComplexSpace a => fastMonomial (additiveBComplexBounded C w).2.2.2.1 n') room := by
      intro w _
      have hd_an : AnalyticAt ℂ
          (fun x : ComplexSpace a => (additiveBComplexBounded C x).2.2.2.1) w :=
        analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
          (analyticAt_snd.comp (hB w (mem_univ w)))))
      exact (fastMonomial_analyticOnNhd n' Set.univ _ (mem_univ _)).comp hd_an
    have hmon_bd : ∀ w ∈ room,
        ‖fastMonomial (additiveBComplexBounded C w).2.2.2.1 n'‖ ≤
          T.fastRadius ^ (∑ i, n' i) := by
      intro w hw
      obtain ⟨_, _, _, _, _, _, hd_w, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
      exact fastMonomial_norm_le T.fastRadius_positive.le hd_w.le n'
    have h2 := isAtomic_prefactor_analytic (d := d) (r := r) (θ₀ := θ₀) (s₀ := s₀) (α₀ := α₀)
      (room := room) (upper := upper)
      (∑ i, ratDenomNum (S.rightPower i) d * (n' i : ℤ),
        -(∑ i, ratDenomNum (S.rightPower i) d * (n' i : ℤ)), 0, 0)
      hmon_an hmon_bd
    exact isAtomic_mul hd hr hθ₀₁ h1 h2
  refine isAtomic_congr hat_sum (max T₀ T_H0) ?_
  intro q Q hqQ hT w hw R hR1 hR2 hqR
  set y := additiveBComplexBounded C w
  obtain ⟨hthr, h4qR, he, hpt⟩ :=
    hact q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR
  have hH_st := h_H0_state q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR1 hR2 hqR
  have hH_ball : h_H0 R q Q w ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [P.ordinaryRadius_positive, (commonRadii_bounds P).2.2.2.2.2.1]
  have hdom_nhd : ∀ᶠ v in nhds (h_H0 R q Q w),
      passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hH_ball) fun v hv =>
      (hpt v (by simpa [Metric.mem_ball, dist_eq_norm] using hv)).1
  have hprof_ball := innerRightProfilesB_ball_lt P hc' hcc Pc upper n hqQ hw
  have hst := stateTaylorCoeff_innerChargeCoeff_eq T n upper hthr h4qR hdom_nhd he hprof_ball hj l
  obtain ⟨hq_ne, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ₀₁ hqQ
  rw [hst]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [fastMonomial_innerRightProfilesB_one_eq S hq_ne hQ_ne y.2.2.2.1 n']

/-! ### 5. Triangular polynomial recursion for `compositionSum` and `isAtomic_initial_coeff` -/

private def truncFlowPoly {n : ℕ} (k : ℕ) (v : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < k),
    Polynomial.monomial ((i : ℕ) + 1) (v i)

private lemma coeff_pow_zero_of_coeff_zero {Q : Polynomial ℂ} (h0 : Q.coeff 0 = 0) :
    ∀ l : ℕ, 1 ≤ l → (Q ^ l).coeff 0 = 0
  | 0, hl => by omega
  | l + 1, _ => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hab0 : ab.1 + ab.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have : ab.2 = 0 := by omega
      rw [this, h0, mul_zero]

private lemma compositionSum_eval_triangular {n : ℕ} (v : Fin n → ℂ) (c : ℕ → ℕ → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    MvPolynomial.eval v (compositionSum n c k) =
      c 0 1 * v ⟨k - 1, by omega⟩ +
      ((∑ l ∈ (Finset.range (k + 1)).filter (fun l => 2 ≤ l),
          c 0 l * ((truncFlowPoly k v) ^ l).coeff k) +
        ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.range (k - j + 1),
          c j l * ((truncFlowPoly k v) ^ l).coeff (k - j)) := by
  let P_full : Polynomial ℂ := ∑ i : Fin n, Polynomial.monomial ((i : ℕ) + 1) (v i)
  let P_lt : Polynomial ℂ := truncFlowPoly k v
  have hmap_flow : Polynomial.map (MvPolynomial.eval v) (flowSeries n) = P_full := by
    unfold flowSeries P_full
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_monomial, MvPolynomial.eval_X]
  have heval_coeff : ∀ l m : ℕ,
      MvPolynomial.eval v (((flowSeries n) ^ l).coeff m) = (P_full ^ l).coeff m := by
    intro l m
    rw [← Polynomial.coeff_map, Polynomial.map_pow, hmap_flow]
  have hPfull_0 : P_full.coeff 0 = 0 := by
    simp [P_full, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hPlt_0 : P_lt.coeff 0 = 0 := by
    simp [P_lt, truncFlowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hcoeff_lt : ∀ m ≤ k - 1, P_full.coeff m = P_lt.coeff m := by
    intro m hm
    simp only [P_full, P_lt, truncFlowPoly, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) + 1 < k)]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ ((i : ℕ) + 1 < k)),
        (if (i : ℕ) + 1 = m then v i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : ¬ ((i : ℕ) + 1 < k) := (Finset.mem_filter.mp hi).2
      have hne : (i : ℕ) + 1 ≠ m := by omega
      simp [hne]
    rw [h2, add_zero]
  have hPfull_k : P_full.coeff k = v ⟨k - 1, by omega⟩ := by
    simp only [P_full, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    let i₀ : Fin n := ⟨k - 1, by omega⟩
    have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ i₀ →
        (if (i : ℕ) + 1 = k then v i else 0) = 0 := by
      intro i _ hne
      have hval_ne : (i : ℕ) + 1 ≠ k := by
        intro heq
        apply hne
        ext
        dsimp [i₀]
        omega
      simp [hval_ne]
    rw [Finset.sum_eq_single i₀ hsingle (by simp)]
    have hi₀_eq : (i₀ : ℕ) + 1 = k := by dsimp [i₀]; omega
    simp only [hi₀_eq, ↓reduceIte]
    rfl
  have hpow_ge2 : ∀ l : ℕ, 2 ≤ l → (P_full ^ l).coeff k = (P_lt ^ l).coeff k := by
    intro l hl2
    have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ l)).symm
    rw [hl_eq, pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha0 : ab.1 = 0
    · rw [ha0, coeff_pow_zero_of_coeff_zero hPfull_0 (l - 1) (by omega),
        coeff_pow_zero_of_coeff_zero hPlt_0 (l - 1) (by omega), zero_mul, zero_mul]
    · by_cases hb0 : ab.2 = 0
      · rw [hb0, hPfull_0, hPlt_0, mul_zero, mul_zero]
      · rw [coeff_pow_congr_le hcoeff_lt (l - 1) ab.1 (by omega),
          hcoeff_lt ab.2 (by omega)]
  unfold compositionSum
  rw [map_sum]
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have herase_eq : (Finset.range (k + 1)).erase 0 = Finset.Icc 1 k := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase_eq]
  have hj0_eq : MvPolynomial.eval v
      (∑ l ∈ Finset.range (k - 0 + 1), MvPolynomial.C (c 0 l) * ((flowSeries n) ^ l).coeff (k - 0)) =
      c 0 1 * v ⟨k - 1, by omega⟩ +
        ∑ l ∈ (Finset.range (k + 1)).filter (fun l => 2 ≤ l),
          c 0 l * (P_lt ^ l).coeff k := by
    simp only [Nat.sub_zero, map_sum, map_mul, MvPolynomial.eval_C, heval_coeff]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun l => 2 ≤ l)]
    have hnot2 : (Finset.range (k + 1)).filter (fun l => ¬ (2 ≤ l)) = {0, 1} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hnot2, Finset.sum_pair (by norm_num)]
    have hk_ne0 : k ≠ 0 := by omega
    have hpow0 : (P_full ^ 0).coeff k = 0 := by
      simp [pow_zero, Polynomial.coeff_one, hk_ne0]
    rw [hpow0, mul_zero, zero_add, pow_one, hPfull_k, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hpow_ge2 l (Finset.mem_filter.mp hl).2]
  have hj_gt_eq : (∑ j ∈ Finset.Icc 1 k, MvPolynomial.eval v
      (∑ l ∈ Finset.range (k - j + 1), MvPolynomial.C (c j l) * ((flowSeries n) ^ l).coeff (k - j))) =
      ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.range (k - j + 1),
        c j l * (P_lt ^ l).coeff (k - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ge1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp only [map_sum, map_mul, MvPolynomial.eval_C, heval_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_pow_congr_le hcoeff_lt l (k - j) (by omega)]
  rw [hj0_eq, hj_gt_eq, add_assoc]

private lemma isAtomic_truncFlowPoly_pow_coeff {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    (hr : additiveAChargeRadius d ≤ r) (hθ₀₁ : 1 ≤ θ₀) {room : Set (ComplexSpace a)} {upper : Bool}
    {n k : ℕ} (v : ℝ → ℂ → ℂ → ComplexSpace a → Fin n → ℂ)
    (hv : ∀ i : Fin n, (i : ℕ) + 1 < k →
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => v R q Q w i)) :
    ∀ l m : ℕ, IsAtomic d r θ₀ s₀ α₀ room upper
      (fun R q Q w => ((truncFlowPoly k (v R q Q w)) ^ l).coeff m)
  | 0, m => by
      by_cases hm : m = 0
      · subst hm
        simpa using isAtomic_one d r θ₀ s₀ α₀ room upper
      · have : (fun R q Q (w : ComplexSpace a) =>
            ((truncFlowPoly k (v R q Q w)) ^ 0).coeff m) = fun _ _ _ _ => 0 := by
          ext; simp [pow_zero, Polynomial.coeff_one, hm]
        rw [this]
        exact isAtomic_zero d r θ₀ s₀ α₀ room upper
  | l + 1, m => by
      have hmul : (fun R q Q (w : ComplexSpace a) =>
          ((truncFlowPoly k (v R q Q w)) ^ (l + 1)).coeff m) =
          fun R q Q w => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((truncFlowPoly k (v R q Q w)) ^ l).coeff ab.1 *
              (truncFlowPoly k (v R q Q w)).coeff ab.2 := by
        ext R q Q w
        rw [pow_succ, Polynomial.coeff_mul]
      rw [hmul]
      refine isAtomic_finset_sum _ _ fun ab _ => ?_
      refine isAtomic_mul hd hr hθ₀₁
        (isAtomic_truncFlowPoly_pow_coeff hd hr hθ₀₁ v hv l ab.1) ?_
      have hbase : (fun R q Q (w : ComplexSpace a) =>
          (truncFlowPoly k (v R q Q w)).coeff ab.2) =
          fun R q Q w => ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < k),
            if (i : ℕ) + 1 = ab.2 then v R q Q w i else 0 := by
        ext R q Q w
        simp [truncFlowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [hbase]
      refine isAtomic_finset_sum _ _ fun i hi => ?_
      split_ifs
      · exact hv i (Finset.mem_filter.mp hi).2
      · exact isAtomic_zero d r θ₀ s₀ α₀ room upper

/-- Actual state bound `‖u_dummy R q Q y 0 0 - S.stateCenter‖ ≤ P.ordinaryRadius / 8` on the wide
clock room above `max T₀ T₁` (and along the entire `[0, 1]` passage path `‖u 0 τ - S.stateCenter‖ < T.stateRadius`). -/
theorem exists_u_dummy_zero_zero_state_le
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w))) :
    ∃ T_H0 : ℝ, ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T_H0 < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖u_dummy R q Q (additiveBComplexBounded C w) 0 0 - (S.stateCenter : ℂ)‖ ≤
          P.ordinaryRadius / 8 := by
  obtain ⟨_, _, _, T₀, hact⟩ := residualPureLeft_small P hc' hcc Pc C upper
  refine ⟨max T₀ T₁, fun q Q hqQ hT w hw R hR1 hR2 hqR => ?_⟩
  set y := additiveBComplexBounded C w
  set u := u_dummy R q Q y
  have hfl := (isDummyTruncatedFlow_iff T n upper R q Q y u).mp
    (hflow q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw R hR1 hR2)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T n Q) :=
    Metric.mem_ball_self (by linarith [dummyRadius_pos T n Q])
  obtain ⟨hinit, hbd⟩ := hfl.2.2 0 h0
  have hstate : ‖u 0 0 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    have := (hbd 0 (left_mem_Icc.mpr zero_le_one)).1
    linarith [T.stateRadius_positive]
  obtain ⟨hthr, hqR16, he, hpt⟩ :=
    hact q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR
  obtain ⟨hmem, _⟩ := hpt (u 0 0) hstate
  have hzero := innerTransformB_zero T n upper hthr hqR16 q Q y (u 0 0) hmem he
  have heq : u 0 0 + T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1 =
      y.2.2.2.2.1 := by
    rw [← hzero]; exact hinit
  obtain ⟨_, _, _, he_ord, _, _, _, _, hy_z, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have han_E : AnalyticOnNhd ℂ
      (fun E => T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) E)
      (Metric.ball 0 T.fastRadius) := by
    intro E hE
    have hdomE : (passagePointB S q Q q y (u 0 0), E) ∈
        {p : AdditiveBPoint S × ComplexSpace S.left.count |
          p.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
            T.stateRadius upper ‖q‖ (16 * R) ∧ ‖p.2‖ < T.fastRadius} :=
      ⟨hmem, by simpa [Metric.mem_ball] using hE⟩
    exact (T.right_tail_analytic true 0 upper ‖q‖ (16 * R) hthr hqR16 _ hdomE).comp
      (analyticAt_const.prod analyticAt_id)
  have h0_E := rightTail_true_zero_at_zero T upper hthr hqR16 hmem
  have hbd_E : ∀ E ∈ Metric.ball (0 : ComplexSpace S.left.count) T.fastRadius,
      ‖T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) E‖ ≤
        T.stateRadius / 8 :=
    fun E hE => (T.pure_left_small upper ‖q‖ (16 * R) _ E hthr hqR16 hmem
      (by simpa [Metric.mem_ball] using hE)).1
  have he_q : ‖y.2.2.1‖ ≤ T.fastRadius / 4 := by
    linarith [A.formal.fastRadius_positive, (commonRadii_bounds P).2.2.2.2.2.2]
  have hs_pos : 0 < T.stateRadius := T.stateRadius_positive
  have hf_pos : 0 < A.formal.fastRadius := A.formal.fastRadius_positive
  have hlip := holo_zero_lip T.fastRadius_positive (by positivity) han_E h0_E hbd_E he_q
  have hdiv_le : 2 * (T.stateRadius / 8) / T.fastRadius ≤
      2 * (T.stateRadius / 8) / A.formal.fastRadius :=
    div_le_div_of_nonneg_left (by positivity) hf_pos
      (by linarith [(commonRadii_bounds P).2.2.2.2.2.2, hf_pos])
  have htail_bd : ‖T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1‖ ≤
      P.ordinaryRadius / 32 := by
    calc ‖T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1‖
        ≤ 2 * (T.stateRadius / 8) / A.formal.fastRadius * ‖y.2.2.1‖ :=
          hlip.trans (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _))
      _ ≤ 2 * (T.stateRadius / 8) / A.formal.fastRadius *
            (7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)) :=
          mul_le_mul_of_nonneg_left he_ord.le (by positivity)
      _ = 7 / 16 * c' * P.ordinaryRadius := by field_simp [hs_pos.ne', hf_pos.ne']; ring
      _ ≤ 7 / 16 * (1 / 4096) * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_right (by linarith) P.ordinaryRadius_positive.le
      _ ≤ P.ordinaryRadius / 32 := by linarith [P.ordinaryRadius_positive]
  have hz_bd : ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ P.ordinaryRadius / 32 := by
    calc ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ 7 / 4 * c' * P.ordinaryRadius := hy_z.le
      _ ≤ 7 / 4 * (1 / 4096) * P.ordinaryRadius :=
          mul_le_mul_of_nonneg_right (by linarith) P.ordinaryRadius_positive.le
      _ ≤ P.ordinaryRadius / 32 := by linarith [P.ordinaryRadius_positive]
  calc ‖u 0 0 - (S.stateCenter : ℂ)‖
      = ‖(y.2.2.2.2.1 - (S.stateCenter : ℂ)) -
          T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1‖ := by
        congr 1; rw [← heq]; ring
    _ ≤ ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ +
          ‖T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y (u 0 0)) y.2.2.1‖ :=
        norm_sub_le _ _
    _ ≤ P.ordinaryRadius / 32 + P.ordinaryRadius / 32 := add_le_add hz_bd htail_bd
    _ ≤ P.ordinaryRadius / 8 := by linarith [P.ordinaryRadius_positive]

/-- Every initial dummy-charge coefficient `cauchyTaylorCoeff (dummyRadius T n Q) (fun P => u P 0) k`
for `1 ≤ k ≤ n` is atomic on the wide clock room. -/
theorem isAtomic_initial_coeff
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w))) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        cauchyTaylorCoeff (dummyRadius T n Q)
          (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) k) := by
  intro d r θ₀ s₀ α₀ room
  obtain ⟨I_H0, hI_in, hI_0, hI_link⟩ :=
    exists_pureLeftFactor_ordinary P hc' hcc Pc C upper n u_dummy T₁ hflow
  obtain ⟨_, _, _, T₀, hact⟩ := residualPureLeft_small P hc' hcc Pc C upper
  obtain ⟨T_H0, h_H0_state⟩ :=
    exists_u_dummy_zero_zero_state_le P hc' hcc Pc C upper n u_dummy T₁ hflow
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ₀₁ : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  let h_H0 : ℝ → ℂ → ℂ → ComplexSpace a → ℂ :=
    fun R q Q w => u_dummy R q Q (additiveBComplexBounded C w) 0 0
  have hat_inv := isAtomic_inv_one_add_pureLeftDeriv P hc' hcc Pc C upper n
    h_H0 I_H0 hI_in hI_0 hI_link T_H0 h_H0_state
  have hat_coeff : ∀ {j : ℕ}, j ≤ n → ∀ l : ℕ,
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        stateTaylorCoeff (innerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
          (h_H0 R q Q w) j l) :=
    fun hj l => isAtomic_stateTaylorCoeff_innerChargeCoeff P hc' hcc Pc C upper n
      h_H0 I_H0 hI_in hI_0 hI_link T_H0 h_H0_state hj l
  let v_vec : ℝ → ℂ → ℂ → ComplexSpace a → Fin n → ℂ := fun R q Q w i =>
    cauchyTaylorCoeff (dummyRadius T n Q)
      (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) ((i : ℕ) + 1)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hkn
    have hv_lt : ∀ i : Fin n, (i : ℕ) + 1 < k →
        IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => v_vec R q Q w i) :=
      fun i hi => ih ((i : ℕ) + 1) hi (Nat.succ_pos _) (by omega)
    let c_fn : ℝ → ℂ → ℂ → ComplexSpace a → ℕ → ℕ → ℂ := fun R q Q w j l =>
      stateTaylorCoeff (innerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
        (h_H0 R q Q w) j l
    have hat_lower1 : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        ∑ l ∈ (Finset.range (k + 1)).filter (fun l => 2 ≤ l),
          c_fn R q Q w 0 l * ((truncFlowPoly k (v_vec R q Q w)) ^ l).coeff k) :=
      isAtomic_finset_sum _ _ fun l _ =>
        isAtomic_mul hd hr hθ₀₁ (hat_coeff (Nat.zero_le n) l)
          (isAtomic_truncFlowPoly_pow_coeff hd hr hθ₀₁ v_vec hv_lt l k)
    have hat_lower2 : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.range (k - j + 1),
          c_fn R q Q w j l * ((truncFlowPoly k (v_vec R q Q w)) ^ l).coeff (k - j)) :=
      isAtomic_finset_sum _ _ fun j hj =>
        isAtomic_finset_sum _ _ fun l _ =>
          isAtomic_mul hd hr hθ₀₁ (hat_coeff ((Finset.mem_Icc.mp hj).2.trans hkn) l)
            (isAtomic_truncFlowPoly_pow_coeff hd hr hθ₀₁ v_vec hv_lt l (k - j))
    have hat_rhs : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        -((1 + c_fn R q Q w 0 1)⁻¹ *
          ((∑ l ∈ (Finset.range (k + 1)).filter (fun l => 2 ≤ l),
              c_fn R q Q w 0 l * ((truncFlowPoly k (v_vec R q Q w)) ^ l).coeff k) +
            ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.range (k - j + 1),
              c_fn R q Q w j l * ((truncFlowPoly k (v_vec R q Q w)) ^ l).coeff (k - j)))) :=
      isAtomic_neg hd hr hθ₀₁ (isAtomic_mul hd hr hθ₀₁ hat_inv (isAtomic_add hat_lower1 hat_lower2))
    refine isAtomic_congr hat_rhs (max (passageCut S Pc) (max T₀ (max T₁ T_H0))) ?_
    intro q Q hqQ hT w hw R hR1 hR2 hqR
    have hcut_Q : passageCut S Pc < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
    have hT01_Q : max T₀ (max T₁ T_H0) < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
    have hT0_Q : T₀ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT01_Q
    have hT1H_Q : max T₁ T_H0 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT01_Q
    have hT1_Q : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT1H_Q
    have hTH_Q : T_H0 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT1H_Q
    set y := additiveBComplexBounded C w
    have hy3 := chargeRoom_to_boundedBox P hc' C hw
    have hu_fl := hflow q Q hqQ hT1_Q w hw R hR1 hR2
    have hinit_all := (dummyFlow_initial P hc' hcc Pc upper n hqQ hcut_Q hy3 hR1 hR2 hu_fl).2
      k hk1 hkn
    have htri := compositionSum_eval_triangular (v_vec R q Q w) (c_fn R q Q w) hk1 hkn
    have hvk_eq : v_vec R q Q w ⟨k - 1, by omega⟩ =
        cauchyTaylorCoeff (dummyRadius T n Q) (fun P_dum => u_dummy R q Q y P_dum 0) k := by
      dsimp [v_vec, y]
      congr 1
      omega
    obtain ⟨hthr, h4qR, he, hpt⟩ := hact q Q hqQ hT0_Q w hw R hR1 hR2 hqR
    have hH_st := h_H0_state q Q hqQ hTH_Q w hw R hR1 hR2 hqR
    have hH_ball : h_H0 R q Q w ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [P.ordinaryRadius_positive, (commonRadii_bounds P).2.2.2.2.2.1]
    have hdom_nhd : ∀ᶠ v in nhds (h_H0 R q Q w),
        passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hH_ball) fun v hv =>
        (hpt v (by simpa [Metric.mem_ball, dist_eq_norm] using hv)).1
    have hprof_ball := innerRightProfilesB_ball_lt P hc' hcc Pc upper n hqQ hw
    have hst0 := stateTaylorCoeff_innerChargeCoeff_eq T n upper hthr h4qR hdom_nhd he
      hprof_ball (Nat.zero_le n) 1
    have hfilter0 : (dummyRightIndices S n).filter (fun n' => (∑ i, S.right.weight i * n' i) = 0) =
        {0} := by
      ext n'
      rw [Finset.mem_filter, Finset.mem_singleton, mem_dummyRightIndices_iff]
      constructor
      · rintro ⟨_, h0⟩
        funext i
        have hi : n' i ≤ ∑ l, S.right.weight l * n' l := by
          calc n' i = 1 * n' i := (one_mul _).symm
            _ ≤ S.right.weight i * n' i := Nat.mul_le_mul_right _ (S.right.positive i)
            _ ≤ ∑ l, S.right.weight l * n' l :=
                Finset.single_le_sum (f := fun l => S.right.weight l * n' l)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (hi.trans h0.le)
      · rintro rfl
        simp
    have hmon0 : fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) 0 = 1 := by
      unfold fastMonomial; simp
    rw [hfilter0, Finset.sum_singleton, hmon0, mul_one, Nat.factorial_one, Nat.cast_one,
      div_one, iteratedDeriv_one] at hst0
    have hdom_H : passagePointB S q Q q y (h_H0 R q Q w) ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
      hdom_nhd.self_of_nhds
    have hderiv_sm : ‖c_fn R q Q w 0 1‖ ≤ 1 / 8 := by
      dsimp [c_fn]
      rw [hst0]
      exact (T.pure_left_small upper ‖q‖ (16 * R) (passagePointB S q Q q y (h_H0 R q Q w))
        y.2.2.1 hthr h4qR hdom_H he).2
    have h1_c_ne : 1 + c_fn R q Q w 0 1 ≠ 0 := by
      have h1 : (1 : ℝ) = ‖(1 + c_fn R q Q w 0 1) - c_fn R q Q w 0 1‖ := by simp
      have h2 : ‖(1 + c_fn R q Q w 0 1) - c_fn R q Q w 0 1‖ ≤
          ‖1 + c_fn R q Q w 0 1‖ + ‖c_fn R q Q w 0 1‖ := norm_sub_le _ _
      exact norm_pos_iff.mp (by linarith)
    change _ at hinit_all
    rw [htri, hvk_eq] at hinit_all
    set vk := cauchyTaylorCoeff (dummyRadius T n Q) (fun P_dum => u_dummy R q Q y P_dum 0) k
    set lower := (∑ l ∈ (Finset.range (k + 1)).filter (fun l => 2 ≤ l),
        c_fn R q Q w 0 l * ((truncFlowPoly k (v_vec R q Q w)) ^ l).coeff k) +
      ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.range (k - j + 1),
        c_fn R q Q w j l * ((truncFlowPoly k (v_vec R q Q w)) ^ l).coeff (k - j)
    have hlin : (1 + c_fn R q Q w 0 1) * vk = -lower := by
      linear_combination hinit_all
    field_simp [h1_c_ne]
    linear_combination hlin

/-- Every weighted monomial `coeffMonomials n v(0) γ` of the initial dummy-charge coefficients
is atomic on the wide clock room. -/
theorem isAtomic_initial_coeffMonomials
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    (γ : weightedIndices n) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      coeffMonomials n
        (fun i : Fin n => cauchyTaylorCoeff (dummyRadius T n Q)
          (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) ((i : ℕ) + 1))
        γ) := by
  intro d r θ₀ s₀ α₀ room
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ₀₁ : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hat_k := isAtomic_initial_coeff P hc' hcc Pc C upper n u_dummy T₁ hflow
  have heval_eq : (fun R q Q (w : ComplexSpace a) =>
      coeffMonomials n
        (fun i : Fin n => cauchyTaylorCoeff (dummyRadius T n Q)
          (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) ((i : ℕ) + 1))
        γ) =
      fun R q Q w => ∏ i ∈ (Finset.univ : Finset (Fin n)),
        (cauchyTaylorCoeff (dummyRadius T n Q)
          (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) ((i : ℕ) + 1)) ^
          (γ.1 i) := by
    ext R q Q w
    unfold coeffMonomials
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [heval_eq]
  refine isAtomic_finset_prod hd hr hθ₀₁ _ _ fun i _ => ?_
  have hat_i : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      cauchyTaylorCoeff (dummyRadius T n Q)
        (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) ((i : ℕ) + 1)) :=
    hat_k ((i : ℕ) + 1) (Nat.succ_pos _) (by omega)
  have hpow_at : ∀ m : ℕ, IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (cauchyTaylorCoeff (dummyRadius T n Q)
        (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0) ((i : ℕ) + 1)) ^ m) := by
    intro m
    induction m with
    | zero => simpa using isAtomic_one d r θ₀ s₀ α₀ room upper
    | succ m ih =>
        have : (fun R q Q (w : ComplexSpace a) =>
            (cauchyTaylorCoeff (dummyRadius T n Q)
              (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0)
              ((i : ℕ) + 1)) ^ (m + 1)) =
            fun R q Q w =>
              (cauchyTaylorCoeff (dummyRadius T n Q)
                (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0)
                ((i : ℕ) + 1)) ^ m *
              cauchyTaylorCoeff (dummyRadius T n Q)
                (fun P_dum => u_dummy R q Q (additiveBComplexBounded C w) P_dum 0)
                ((i : ℕ) + 1) := by
          ext; rw [pow_succ]
        rw [this]
        exact isAtomic_mul hd hr hθ₀₁ ih hat_i
  exact hpow_at (γ.1 i)

end Hilbert16.AdditiveB
