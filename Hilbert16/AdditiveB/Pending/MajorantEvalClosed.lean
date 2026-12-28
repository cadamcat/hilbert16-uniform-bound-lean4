import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.PrimitiveModels
/-! # The value of the composition majorant in closed form -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Put `c := residualCauchyConstant S`, `x j := c y j / S.profileRadius ≤ 1/2`.
(1) The value of the substitution at `y` is the value of `realFastPolynomial N ĝ` at
`Fin.snoc y Z'` (or `Fin.lastCases`), `Z' := eval y (realFastPolynomial N β)`
(`MvPolynomial.eval₂Hom` composed with `eval` is `eval` at the evaluated substitution:
`MvPolynomial.eval_eval₂Hom`/`MvPolynomial.eval₂_comp_left`, or induction via `MvPolynomial.induction_on`);
`0 ≤ Z' ≤ Z` and `c Z' / r ≤ 1/2`. (2) `realFastPolynomial` is a sum over the multi-indices of
total degree `≤ N` (distinct finsupps, `Finsupp.equivFunOnFinite` injective) of `ĝ_α y^{α_fast} Z'^{α_last}`,
all terms `≥ 0`; bound it by the sum over the box `Fin (N+1)`-valued indices of
`S.field.bound * (∏ⱼ x j ^ α j) * (c Z' / r) ^ α last` minus the term with zero fast part,
i.e. `bound * ((∏ⱼ Σ_{a ≤ N} x j ^ a) - 1) * Σ_{k ≤ N} (c Z'/r)^k` (`Finset.prod_univ_sum` over
`Fintype.piFinset`), and use `Σ_{a ≤ N} x^a ≤ (1 - x)⁻¹` (`geom_sum_le`-type, `x ≤ 1/2`) and
`Σ_k (c Z'/r)^k ≤ 2`. -/

private lemma geomSum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
  have hmul : (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = 1 - x ^ n := geom_sum_mul_neg x n
  have hpos : 0 < 1 - x := by linarith
  have hnum : 1 - x ^ n ≤ 1 := by
    have : 0 ≤ x ^ n := pow_nonneg hx0 n
    linarith
  calc
    ∑ i ∈ Finset.range n, x ^ i
        = (∑ i ∈ Finset.range n, x ^ i) * ((1 - x) * (1 - x)⁻¹) := by
          rw [mul_inv_cancel₀ hpos.ne', mul_one]
    _ = ((∑ i ∈ Finset.range n, x ^ i) * (1 - x)) * (1 - x)⁻¹ := by rw [mul_assoc]
    _ = (1 - x ^ n) * (1 - x)⁻¹ := by rw [hmul]
    _ ≤ 1 * (1 - x)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)
    _ = (1 - x)⁻¹ := by rw [one_mul]

private lemma geomSum_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ 2 := by
  have hx1 : x < 1 := lt_of_le_of_lt hx (by norm_num)
  have hle := geomSum_le_inv hx0 hx1 n
  have hpos : 0 < 1 - x := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num)).mpr hhalf
  have htwo : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  exact hle.trans (hinv.trans_eq htwo)

private lemma half_of_twice_le {c r a : ℝ} (hr : 0 < r) (h : 2 * c * a ≤ r) :
    c * a / r ≤ 1 / 2 := by
  rw [div_le_iff₀ hr]
  linarith
/-- At a point of the half fast polydisk, with the transformation majorant of value at most
`Z ≤ r / (2c)`, the composition majorant has value at most twice the field bound times
`∏ⱼ (1 - c yⱼ / ρ)⁻¹ - 1`. Source: `06-additive.tex:365–389`. -/
theorem eval_residualComposition_le (S : AdditiveBSpec) (N : ℕ) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (y : Fin (S.left.count + S.right.count) → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hyc : ∀ j, 2 * residualCauchyConstant S * y j ≤ S.profileRadius) (Z : ℝ)
    (hZ : MvPolynomial.eval y (realFastPolynomial N β) ≤ Z)
    (hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius) :
    MvPolynomial.eval y ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β)) (realFastPolynomial N (residualFieldMajorant S))) ≤
      2 * S.field.bound *
        ((∏ j, (1 - residualCauchyConstant S * y j / S.profileRadius)⁻¹) - 1) := by
  classical
  let n : ℕ := S.left.count + S.right.count
  let c : ℝ := residualCauchyConstant S
  let ρ : ℝ := S.profileRadius
  let r : ℝ := S.stateRadius
  let B : ℝ := S.field.bound
  have hρ : 0 < ρ := S.profileRadius_positive
  have hr : 0 < r := S.stateRadius_positive
  have hB : 0 < B := S.field.bound_positive
  have hc : 0 < c := by
    unfold c residualCauchyConstant
    have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hnat : (0 : ℝ) < ((S.left.count + S.right.count + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (S.left.count + S.right.count)
    positivity
  let T : MvPolynomial (Fin n) ℝ := realFastPolynomial N β
  let Z' : ℝ := MvPolynomial.eval y T
  let z : Fin (n + 1) → ℝ := fun i => if h : (i : ℕ) < n then y ⟨i, h⟩ else Z'
  let x : Fin n → ℝ := fun j => c * y j / ρ
  let w : ℝ := c * Z' / r
  have hcast (j : Fin n) : Fin.castSucc j = Fin.castAdd 1 j := by
    unfold Fin.castSucc
    rfl
  have hZ'0 : 0 ≤ Z' := by
    unfold Z' T realFastPolynomial
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_nonneg ?_
    intro μ _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
    refine mul_nonneg (hβ _) ?_
    refine Finset.prod_nonneg ?_
    intro i _
    exact pow_nonneg (hy i) _
  have hZ'Z : Z' ≤ Z := hZ
  have hx0 : ∀ j, 0 ≤ x j := fun j => div_nonneg (mul_nonneg hc.le (hy j)) hρ.le
  have hx_le : ∀ j, x j ≤ 1 / 2 := fun j => half_of_twice_le hρ (hyc j)
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg hc.le hZ'0) hr.le
  have hw_le : w ≤ 1 / 2 := by
    have hmul : c * Z' ≤ c * Z := mul_le_mul_of_nonneg_left hZ'Z hc.le
    have hdiv : c * Z' / r ≤ c * Z / r := div_le_div_of_nonneg_right hmul hr.le
    exact hdiv.trans (half_of_twice_le hr hZc)
  have hz_fast (j : Fin n) : z (Fin.castSucc j) = y j := by
    have hlt : ((Fin.castSucc j : Fin (n + 1)) : ℕ) < n := j.isLt
    simp [z, hcast]
  have hz_last : z (Fin.last n) = Z' := by
    simp [z, Fin.last]
  let formula : (Fin (n + 1) → Fin (N + 1)) → ℝ := fun μ =>
    B * (∏ j : Fin n, x j ^ (μ (Fin.castSucc j)).val) * w ^ (μ (Fin.last n)).val
  have hformula0 : ∀ μ, 0 ≤ formula μ := by
    intro μ
    unfold formula
    refine mul_nonneg (mul_nonneg hB.le ?_) (pow_nonneg hw0 _)
    exact Finset.prod_nonneg fun j _ => pow_nonneg (hx0 j) _
  have hx_mul (j : Fin n) : (c / ρ) * y j = x j := by
    unfold x
    rw [div_mul_eq_mul_div₀]
  have hw_mul : (c / r) * Z' = w := by
    unfold w
    rw [div_mul_eq_mul_div₀]
  have hpow_fast (j : Fin n) (e : ℕ) : (c / ρ) ^ e * y j ^ e = x j ^ e := by
    rw [← mul_pow, hx_mul]
  have hpow_state (k : ℕ) : (c / r) ^ k * Z' ^ k = w ^ k := by
    rw [← mul_pow, hw_mul]
  have hprod_pow (e : Fin n → ℕ) :
      (c / ρ) ^ (∑ j, e j) * ∏ j, y j ^ e j = ∏ j, x j ^ e j := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    exact hpow_fast j (e j)
  have hclosed (μ : Fin (n + 1) → Fin (N + 1)) :
      B * (c / ρ) ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
          (c / r) ^ (μ (Fin.last n)).val * ∏ i, z i ^ (μ i).val =
        formula μ := by
    rw [Fin.prod_univ_castSucc (fun i => z i ^ (μ i).val)]
    simp only [hz_fast, hz_last]
    have hs := hprod_pow (fun j => (μ (Fin.castSucc j)).val)
    have hk := hpow_state (μ (Fin.last n)).val
    calc
      B * (c / ρ) ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
            (c / r) ^ (μ (Fin.last n)).val *
            ((∏ j : Fin n, y j ^ (μ (Fin.castSucc j)).val) * Z' ^ (μ (Fin.last n)).val)
          = B * ((c / ρ) ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
              ∏ j : Fin n, y j ^ (μ (Fin.castSucc j)).val) *
            ((c / r) ^ (μ (Fin.last n)).val * Z' ^ (μ (Fin.last n)).val) := by ring
      _ = B * (∏ j : Fin n, x j ^ (μ (Fin.castSucc j)).val) * w ^ (μ (Fin.last n)).val := by
        rw [hs, hk]
      _ = formula μ := by simp [formula, mul_assoc]
  let fastZero : (Fin (n + 1) → Fin (N + 1)) → Prop :=
    fun μ => ∀ j : Fin n, μ (Fin.castSucc j) = 0
  have hzero_iff (μ : Fin (n + 1) → Fin (N + 1)) :
      fastZero μ ↔ ∀ j : Fin n, (μ (Fin.castAdd 1 j)).val = 0 := by
    constructor <;> intro h j
    · simpa [hcast] using congr_arg Fin.val (h j)
    · exact Fin.ext (by simpa [hcast] using h j)
  have hmon (μ : Fin (n + 1) → Fin (N + 1)) :
      MvPolynomial.eval z (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
          (residualFieldMajorant S (fun i => (μ i).val))) =
        if fastZero μ then 0 else formula μ := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    by_cases hμ : fastZero μ
    · have hcond : ∀ j : Fin n, (fun i => (μ i).val) (Fin.castAdd 1 j) = 0 :=
        (hzero_iff μ).mp hμ
      unfold residualFieldMajorant
      rw [ite_eq_left hcond, ite_eq_left hμ]
      simp
    · have hcond : ¬ ∀ j : Fin n, (fun i => (μ i).val) (Fin.castAdd 1 j) = 0 :=
        fun hall => hμ ((hzero_iff μ).mpr hall)
      unfold residualFieldMajorant
      rw [ite_eq_right hcond, ite_eq_right hμ]
      have hcl := hclosed μ
      simp_rw [hcast] at hcl
      simpa [mul_assoc] using hcl
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hid : ((MvPolynomial.eval y).comp MvPolynomial.C) = RingHom.id ℝ := by
    ext a
    simp
  rw [hid, MvPolynomial.eval₂_id]
  have hz_eval :
      (fun i : Fin (n + 1) =>
        MvPolynomial.eval y (if h : (i : ℕ) < n then MvPolynomial.X ⟨i, h⟩ else T)) = z := by
    funext i
    by_cases h : (i : ℕ) < n
    · simp [z, h, MvPolynomial.eval_X]
    · simp [z, h, T, Z']
  rw [hz_eval]
  rw [realFastPolynomial, MvPolynomial.eval_sum]
  let deg : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  have heval :
      ∑ μ ∈ deg, MvPolynomial.eval z (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
          (residualFieldMajorant S (fun i => (μ i).val))) =
        ∑ μ ∈ deg.filter fun μ => ¬ fastZero μ, formula μ := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.sum_filter (fun μ => ¬ fastZero μ) formula).symm
    intro μ _
    rw [hmon μ, ← ite_not]
  rw [heval]
  have hsub :
      (deg.filter fun μ => ¬ fastZero μ) ⊆ Finset.univ.filter fun μ => ¬ fastZero μ := by
    intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    exact hμ.2
  have hle_box :
      ∑ μ ∈ deg.filter fun μ => ¬ fastZero μ, formula μ ≤
        ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun μ _ _ => hformula0 μ
  let Sj : Fin n → ℝ := fun j => ∑ a : Fin (N + 1), x j ^ a.val
  let Sw : ℝ := ∑ a : Fin (N + 1), w ^ a.val
  have hSj_range (j : Fin n) : Sj j = ∑ i ∈ Finset.range (N + 1), x j ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => x j ^ i) (N + 1)
  have hSw_range : Sw = ∑ i ∈ Finset.range (N + 1), w ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => w ^ i) (N + 1)
  have hSj_ge (j : Fin n) : 1 ≤ Sj j := by
    rw [hSj_range, Finset.sum_range_succ']
    simp only [pow_zero]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => pow_nonneg (hx0 j) _)
  have hSj_le (j : Fin n) : Sj j ≤ (1 - x j)⁻¹ := by
    rw [hSj_range]
    exact geomSum_le_inv (hx0 j) (lt_of_le_of_lt (hx_le j) (by norm_num)) (N + 1)
  have hSw_nonneg : 0 ≤ Sw := by
    rw [hSw_range]
    exact Finset.sum_nonneg fun _ _ => pow_nonneg hw0 _
  have hSw_le : Sw ≤ 2 := by
    rw [hSw_range]
    exact geomSum_le_two hw0 hw_le (N + 1)
  have hfast_sum :
      ∑ a : Fin n → Fin (N + 1), ∏ j, x j ^ (a j).val = ∏ j, Sj j := by
    simpa [Sj, Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin (N + 1))))
        (fun j (t : Fin (N + 1)) => x j ^ t.val)).symm
  have hSw_fin : ∑ k : Fin (N + 1), w ^ k.val = Sw := by
    rw [hSw_range, ← Fin.sum_univ_eq_sum_range (fun i => w ^ i) (N + 1)]
  have hbox :
      ∑ μ : Fin (n + 1) → Fin (N + 1), formula μ = B * (∏ j, Sj j) * Sw := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin (N + 1))) formula]
    have hsnoc (p : Fin (N + 1) × (Fin n → Fin (N + 1))) :
        (Fin.snocEquiv (fun _ => Fin (N + 1))) p = Fin.snoc p.2 p.1 := by
      funext i
      rfl
    simp_rw [hsnoc, Fintype.sum_prod_type]
    have hterm :
        ∀ k : Fin (N + 1), ∀ a : Fin n → Fin (N + 1),
          formula (Fin.snoc a k) =
            B * (∏ j, x j ^ (a j).val) * w ^ k.val := by
      intro k a
      simp [formula, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hterm]
    have hpull :
        ∑ k : Fin (N + 1), ∑ a : Fin n → Fin (N + 1),
            B * (∏ j, x j ^ (a j).val) * w ^ k.val =
          (∑ a : Fin n → Fin (N + 1), B * ∏ j, x j ^ (a j).val) *
            ∑ k : Fin (N + 1), w ^ k.val := by
      have hinner :
          ∑ k : Fin (N + 1), ∑ a : Fin n → Fin (N + 1),
              B * (∏ j, x j ^ (a j).val) * w ^ k.val =
            ∑ k : Fin (N + 1),
              (∑ a : Fin n → Fin (N + 1), B * ∏ j, x j ^ (a j).val) * w ^ k.val := by
        refine Finset.sum_congr rfl ?_
        intro k _
        simpa [mul_assoc] using
          (Finset.sum_mul (Finset.univ : Finset (Fin n → Fin (N + 1)))
            (fun a => B * ∏ j, x j ^ (a j).val) (w ^ k.val)).symm
      rw [hinner, ← Finset.mul_sum]
    rw [hpull, ← Finset.mul_sum, hfast_sum, hSw_fin]
  let e : Fin (N + 1) → Fin (n + 1) → Fin (N + 1) :=
    fun k => Fin.snoc (fun _ : Fin n => (0 : Fin (N + 1))) k
  have hzero_sum : ∑ μ ∈ Finset.univ.filter fastZero, formula μ = B * Sw := by
    have hinj : Set.InjOn e (Finset.univ : Finset (Fin (N + 1))) := by
      intro a _ b _ h
      have := congr_fun h (Fin.last n)
      simpa [e, Fin.snoc_last] using this
    have himage : Finset.univ.filter fastZero = (Finset.univ : Finset (Fin (N + 1))).image e := by
      ext μ
      constructor
      · intro hμ
        refine Finset.mem_image.2 ⟨μ (Fin.last n), Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : (i : ℕ) < n
        · dsimp [e]
          rw [← Fin.castSucc_castLT i hi, Fin.snoc_castSucc]
          exact ((Finset.mem_filter.1 hμ).2 (Fin.castLT i hi)).symm
        · rw [Fin.eq_last_of_not_lt hi]
          simp [e, Fin.snoc_last]
      · intro hμ
        rcases Finset.mem_image.1 hμ with ⟨k, _, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        intro j
        simp [e, Fin.snoc_castSucc]
    rw [himage, Finset.sum_image hinj]
    have htermk : ∀ k : Fin (N + 1), formula (e k) = B * w ^ k.val := by
      intro k
      simp [formula, e, Fin.snoc_castSucc, Fin.snoc_last, pow_zero, Finset.prod_const_one, mul_one]
    simp_rw [htermk, ← Finset.mul_sum]
    rfl
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1)))
      fastZero formula
  have hpos_sum :
      ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ =
        B * ((∏ j, Sj j) - 1) * Sw := by
    have hsum : ∑ μ ∈ Finset.univ.filter fastZero, formula μ +
        ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ =
        ∑ μ, formula μ := hsplit
    rw [hzero_sum, hbox] at hsum
    calc
      ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ
          = ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ + B * Sw - B * Sw := by
            ring
      _ = (B * Sw + ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ) - B * Sw := by
            ring
      _ = B * (∏ j, Sj j) * Sw - B * Sw := by rw [hsum]
      _ = B * ((∏ j, Sj j) - 1) * Sw := by ring
  have hprod_le : ∏ j, Sj j ≤ ∏ j, (1 - x j)⁻¹ := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      exact (hSj_ge j).trans' zero_le_one
    · intro j _
      exact hSj_le j
  have hprod_one : (1 : ℝ) ≤ ∏ j, Sj j := by
    rw [← Finset.prod_const_one]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      exact zero_le_one
    · intro j _
      exact hSj_ge j
  have hfinal :
      B * ((∏ j, Sj j) - 1) * Sw ≤
        2 * B * ((∏ j, (1 - x j)⁻¹) - 1) := by
    have hdiff : (∏ j, Sj j) - 1 ≤ (∏ j, (1 - x j)⁻¹) - 1 := by linarith
    have hdiff0 : 0 ≤ (∏ j, Sj j) - 1 := by linarith
    have hBdiff : 0 ≤ B * ((∏ j, Sj j) - 1) := mul_nonneg hB.le hdiff0
    have hscale : B * ((∏ j, Sj j) - 1) ≤ B * ((∏ j, (1 - x j)⁻¹) - 1) :=
      mul_le_mul_of_nonneg_left hdiff hB.le
    calc
      B * ((∏ j, Sj j) - 1) * Sw
          ≤ B * ((∏ j, Sj j) - 1) * 2 :=
            mul_le_mul_of_nonneg_left hSw_le hBdiff
      _ ≤ B * ((∏ j, (1 - x j)⁻¹) - 1) * 2 :=
            mul_le_mul_of_nonneg_right hscale (by norm_num)
      _ = 2 * B * ((∏ j, (1 - x j)⁻¹) - 1) := by ring
  have hgoal :
      ∑ μ ∈ Finset.univ.filter fun μ => ¬ fastZero μ, formula μ ≤
        2 * B * ((∏ j, (1 - x j)⁻¹) - 1) := by
    rw [hpos_sum]
    exact hfinal
  exact hle_box.trans hgoal

end Hilbert16.AdditiveB
