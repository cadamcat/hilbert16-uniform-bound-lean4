import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
/-! # Monomials of a triangular polynomial flow -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Finset Filter MeasureTheory
open scoped BigOperators Interval Topology

private lemma indexWeight_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    indexWeight (α + β) = indexWeight α + indexWeight β := by
  simp only [indexWeight, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma indexWeight_single {n : ℕ} (i : Fin n) :
    indexWeight (Finsupp.single i 1) = (i : ℕ) + 1 := by
  unfold indexWeight
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_eq_same]
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma le_indexWeight {n : ℕ} (β : Fin n →₀ ℕ) (i : Fin n) : β i ≤ indexWeight β := by
  unfold indexWeight
  have hmul : β i ≤ ((i : ℕ) + 1) * β i := by
    simpa [one_mul] using Nat.mul_le_mul_right (β i) (Nat.le_add_left 1 (i : ℕ))
  refine hmul.trans ?_
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun j : Fin n => ((j : ℕ) + 1) * β j) (Finset.mem_univ i)]
  exact Nat.le_add_right _ _

private lemma mem_weightedIndices_iff {n : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ weightedIndices n ↔ (∀ i, α i ≤ n) ∧ indexWeight α ≤ n := by
  constructor
  · intro h
    rw [weightedIndices, Finset.mem_filter] at h
    rcases h with ⟨himg, hw⟩
    refine ⟨?_, hw⟩
    rw [Finset.mem_image] at himg
    obtain ⟨f, hf, rfl⟩ := himg
    rw [Finset.mem_image] at hf
    obtain ⟨φ, -, rfl⟩ := hf
    intro i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.lt_succ_iff.mp (φ i).isLt
  · rintro ⟨hbound, hw⟩
    rw [weightedIndices, Finset.mem_filter]
    refine ⟨?_, hw⟩
    rw [Finset.mem_image]
    refine ⟨fun i => α i, ?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le (hbound i)⟩, Finset.mem_univ _, rfl⟩
    · ext i
      rw [Finsupp.coe_equivFunOnFinite_symm]

private lemma monomialFlowMatrix_weight_lt {n : ℕ} {F : Fin n → MvPolynomial (Fin n) ℂ}
    (hFw : ∀ k β, (F k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1) {α β : Fin n →₀ ℕ}
    (hβ : monomialFlowMatrix F α β ≠ 0) : indexWeight β < indexWeight α := by
  classical
  unfold monomialFlowMatrix at hβ
  rw [MvPolynomial.coeff_sum] at hβ
  obtain ⟨k, -, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [MvPolynomial.coeff_mul] at hcoeff
  obtain ⟨⟨γ, δ⟩, hγδ, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [HasAntidiagonal.mem_antidiagonal] at hγδ
  have hsum : γ + δ = β := hγδ
  have hγ : (MvPolynomial.pderiv k (MvPolynomial.monomial α (1 : ℂ))).coeff γ ≠ 0 := by
    intro h
    exact hmul (by rw [h, zero_mul])
  have hδ : (F k).coeff δ ≠ 0 := by
    intro h
    exact hmul (by rw [h, mul_zero])
  rw [MvPolynomial.coeff_pderiv] at hγ
  have hmon : (MvPolynomial.monomial α (1 : ℂ)).coeff (γ + Finsupp.single k 1) ≠ 0 := by
    intro h
    exact hγ (by rw [h, zero_mul])
  have hEq : α = γ + Finsupp.single k 1 := by
    rw [MvPolynomial.coeff_monomial] at hmon
    split_ifs at hmon with hEq
    · exact hEq
    · exact (hmon rfl).elim
  rw [← hsum, hEq, indexWeight_add, indexWeight_add, indexWeight_single]
  exact Nat.add_lt_add_left (hFw k δ hδ) (indexWeight γ)

private lemma monomialFlowMatrix_mem_weightedIndices {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) ℂ}
    (hFw : ∀ k β, (F k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1)
    {α β : Fin n →₀ ℕ} (hα : α ∈ weightedIndices n) (hβ : monomialFlowMatrix F α β ≠ 0) :
    β ∈ weightedIndices n := by
  have hlt := monomialFlowMatrix_weight_lt hFw hβ
  have hαle : indexWeight α ≤ n := (mem_weightedIndices_iff.mp hα).2
  have hβle : indexWeight β ≤ n := (Nat.le_of_lt hlt).trans hαle
  exact mem_weightedIndices_iff.mpr ⟨fun i => (le_indexWeight β i).trans hβle, hβle⟩

private lemma eval_eq_weightedSum {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (hP : ∀ β, P.coeff β ≠ 0 → β ∈ weightedIndices n) (x : Fin n → ℂ) :
    MvPolynomial.eval x P =
      ∑ β ∈ weightedIndices n,
        P.coeff β * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℂ)) := by
  rw [MvPolynomial.eval_eq]
  have hsupp : P.support ⊆ weightedIndices n := fun β hβ => hP β (MvPolynomial.mem_support_iff.mp hβ)
  have hrewrite :
      ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, x i ^ d i =
        ∑ d ∈ P.support, P.coeff d * MvPolynomial.eval x (MvPolynomial.monomial d (1 : ℂ)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  rw [hrewrite]
  exact Finset.sum_subset hsupp fun β _ hnot => by
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

private lemma eval_pderiv_monomial_eq {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial α (1 : ℂ))) =
      (α i : ℂ) * x i ^ (α i - 1) * ∏ j ∈ Finset.univ.erase i, x j ^ α j := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  let βi : Fin n →₀ ℕ := α - Finsupp.single i 1
  have hsplit :=
    (Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun j => x j ^ βi j) (Finset.mem_univ i)).symm
  rw [hsplit, mul_assoc]
  have hself : βi i = α i - 1 := by
    unfold βi
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
  have hother : ∀ j ∈ Finset.univ.erase i, βi j = α j := by
    intro j hj
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    unfold βi
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hjne, tsub_zero]
  simp_rw [hself]
  refine congrArg (fun z => (α i : ℂ) * (x i ^ (α i - 1) * z)) ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hother j hj]

private lemma monomial_velocity_eq {n : ℕ} (a : ℂ) (x : Fin n → ℂ)
    (F : Fin n → MvPolynomial (Fin n) ℂ)
    (hFw : ∀ k β, (F k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1)
    {α : Fin n →₀ ℕ} (hα : α ∈ weightedIndices n) :
    (∑ i, (∏ j ∈ Finset.univ.erase i, x j ^ α j) *
        ((α i : ℂ) * x i ^ (α i - 1) * (a * MvPolynomial.eval x (F i)))) =
      a * ∑ β ∈ weightedIndices n,
        monomialFlowMatrix F α β * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℂ)) := by
  have hterm : ∀ i,
      (∏ j ∈ Finset.univ.erase i, x j ^ α j) *
          ((α i : ℂ) * x i ^ (α i - 1) * (a * MvPolynomial.eval x (F i))) =
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial α (1 : ℂ))) *
          (a * MvPolynomial.eval x (F i)) := by
    intro i
    rw [eval_pderiv_monomial_eq, mul_left_comm, ← mul_assoc]
  simp_rw [hterm]
  have hpull : ∀ i,
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial α (1 : ℂ))) *
          (a * MvPolynomial.eval x (F i)) =
        a * (MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial α (1 : ℂ))) *
          MvPolynomial.eval x (F i)) := fun _ => by rw [← mul_left_comm]
  simp_rw [hpull, ← Finset.mul_sum]
  refine congrArg (fun z => a * z) ?_
  simp_rw [← MvPolynomial.eval_mul]
  rw [← MvPolynomial.eval_sum]
  exact eval_eq_weightedSum _
    (fun β hβ => monomialFlowMatrix_mem_weightedIndices hFw hα hβ) x

private lemma continuousOn_eval_monomial {n : ℕ} {v : ℝ → Fin n → ℂ}
    (hv : ∀ k, ContinuousOn (fun t => v t k) (Icc (0 : ℝ) 1)) (α : Fin n →₀ ℕ) :
    ContinuousOn (fun t => MvPolynomial.eval (v t) (MvPolynomial.monomial α (1 : ℂ)))
      (Icc (0 : ℝ) 1) := by
  refine (continuousOn_finsetProd (Finset.univ : Finset (Fin n))
    fun i _ => (hv i).pow (α i)).congr ?_
  intro t _
  dsimp
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private lemma continuousOn_eval_F {n : ℕ} {v : ℝ → Fin n → ℂ}
    {F : ℝ → Fin n → MvPolynomial (Fin n) ℂ}
    (hv : ∀ k, ContinuousOn (fun t => v t k) (Icc (0 : ℝ) 1))
    (hFc : ∀ k β, ContinuousOn (fun t => (F t k).coeff β) (Icc (0 : ℝ) 1))
    (hFw : ∀ t k β, (F t k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1) (k : Fin n) :
    ContinuousOn (fun t => MvPolynomial.eval (v t) (F t k)) (Icc (0 : ℝ) 1) := by
  refine (continuousOn_finsetSum (weightedIndices n) fun β _ =>
    (hFc k β).mul (continuousOn_eval_monomial hv β)).congr ?_
  intro t _
  exact eval_eq_weightedSum (F t k) (fun β hβ => by
    have hw := hFw t k β hβ
    have hkn : (k : ℕ) + 1 ≤ n := Nat.succ_le_of_lt k.isLt
    have hwle : indexWeight β ≤ n := Nat.le_of_lt (hw.trans_le hkn)
    exact mem_weightedIndices_iff.mpr ⟨fun i => (le_indexWeight β i).trans hwle, hwle⟩) (v t)

private lemma continuousOn_monomialFlowEntry {n : ℕ}
    {F : ℝ → Fin n → MvPolynomial (Fin n) ℂ}
    (hFc : ∀ k β, ContinuousOn (fun t => (F t k).coeff β) (Icc (0 : ℝ) 1))
    (α β : Fin n →₀ ℕ) :
    ContinuousOn (fun t => monomialFlowMatrix (F t) α β) (Icc (0 : ℝ) 1) := by
  classical
  refine (continuousOn_finsetSum Finset.univ fun k _ =>
      continuousOn_finsetSum (HasAntidiagonal.antidiagonal β) fun γδ _ => by
        exact (continuousOn_const :
          ContinuousOn (fun _ : ℝ =>
            (MvPolynomial.pderiv k (MvPolynomial.monomial α (1 : ℂ))).coeff γδ.1)
            (Icc (0 : ℝ) 1)).mul (hFc k γδ.2)).congr ?_
  intro t _
  unfold monomialFlowMatrix
  dsimp
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coeff_mul]

private lemma hasDerivAt_coord {n : ℕ} {a : ℝ → ℂ} {v : ℝ → Fin n → ℂ}
    {F : ℝ → Fin n → MvPolynomial (Fin n) ℂ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hv : ∀ k, ContinuousOn (fun t => v t k) (Icc (0 : ℝ) 1))
    (hFc : ∀ k β, ContinuousOn (fun t => (F t k).coeff β) (Icc (0 : ℝ) 1))
    (hFw : ∀ t k β, (F t k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1)
    (hrec : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      v τ k = v 0 k + ∫ t in (0 : ℝ)..τ, a t * MvPolynomial.eval (v t) (F t k))
    (k : Fin n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => v t k) (a x * MvPolynomial.eval (v x) (F x k)) x := by
  let integrand : ℝ → ℂ := fun t => a t * MvPolynomial.eval (v t) (F t k)
  have hg : ContinuousOn integrand (Icc (0 : ℝ) 1) :=
    ha.mul (continuousOn_eval_F hv hFc hFw k)
  have hint : IntervalIntegrable integrand volume 0 x :=
    (hg.mono (Icc_subset_Icc (le_refl (0 : ℝ)) hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hcont : ContinuousAt integrand x := hg.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hsm : StronglyMeasurableAtFilter integrand (𝓝 x) :=
    ⟨Ioo (0 : ℝ) 1, Ioo_mem_nhds hx.1 hx.2,
      (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet⟩
  have hInt := intervalIntegral.integral_hasDerivAt_right hint hsm hcont
  have heq : (fun u => v u k) =ᶠ[𝓝 x]
      (fun u => v 0 k + ∫ t in (0 : ℝ)..u, integrand t) :=
    eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun u hu => hrec k u hu
  exact ((hasDerivAt_const x (v 0 k)).add hInt).congr_of_eventuallyEq heq
    |>.congr_deriv (zero_add _)

private lemma hasDerivAt_monomial_eval {n : ℕ} {a : ℝ → ℂ} {v : ℝ → Fin n → ℂ}
    {F : ℝ → Fin n → MvPolynomial (Fin n) ℂ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hv : ∀ k, ContinuousOn (fun t => v t k) (Icc (0 : ℝ) 1))
    (hFc : ∀ k β, ContinuousOn (fun t => (F t k).coeff β) (Icc (0 : ℝ) 1))
    (hFw : ∀ t k β, (F t k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1)
    (hrec : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      v τ k = v 0 k + ∫ t in (0 : ℝ)..τ, a t * MvPolynomial.eval (v t) (F t k))
    {α : Fin n →₀ ℕ} (hα : α ∈ weightedIndices n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => MvPolynomial.eval (v t) (MvPolynomial.monomial α (1 : ℂ)))
      (a x * ∑ β ∈ weightedIndices n,
        monomialFlowMatrix (F x) α β *
          MvPolynomial.eval (v x) (MvPolynomial.monomial β (1 : ℂ))) x := by
  have hpow : ∀ i, HasDerivAt (fun t => (v t i) ^ α i)
      ((α i : ℂ) * (v x i) ^ (α i - 1) *
        (a x * MvPolynomial.eval (v x) (F x i))) x :=
    fun i => (hasDerivAt_coord ha hv hFc hFw hrec i hx).fun_pow (α i)
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun i t => (v t i) ^ α i)
    (f' := fun i => (α i : ℂ) * (v x i) ^ (α i - 1) *
      (a x * MvPolynomial.eval (v x) (F x i)))
    (fun i _ => hpow i)
  have heval : (fun t => MvPolynomial.eval (v t) (MvPolynomial.monomial α (1 : ℂ))) =ᶠ[𝓝 x]
      (fun t => ∏ i, (v t i) ^ α i) :=
    Filter.Eventually.of_forall fun t => by
      dsimp
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hvel := monomial_velocity_eq (a x) (v x) (F x) (fun k β hk => hFw x k β hk) hα
  simp only [smul_eq_mul] at hprod
  exact (hprod.congr_of_eventuallyEq heval).congr_deriv hvel

/-- If `v_k (τ) = v_k (0) + ∫_0^τ a(t) F_k(t)(v(t)) dt` with `F_k (t)` a polynomial of weight at most `k` (the variable `k` has weight
`k + 1`), every monomial of weight at most `n` solves the linear system with the matrix `monomialFlowMatrix (F t)`, which strictly lowers
the weight.
Proof sketch. Triangularity: `pderiv k (X^α)` has weight `wt α - (k + 1)` (or vanishes), `F_k` weight `≤ k`, so every monomial of
the product has weight `< wt α`. The system: by `hrec`, the fundamental theorem of calculus (`intervalIntegral.integral_hasDerivWithinAt_right`
or `integral_hasDerivAt_right` with the continuous integrand: `ha`, `hv`, `hFc`, finite sums) gives `HasDerivWithinAt (fun t => v t k)
(a τ * eval (v τ) (F τ k)) (Icc 0 1) τ`; the chain rule for the polynomial `X^α` (`MvPolynomial.eval` of a product of powers, product rule)
gives the derivative `∑_k eval (v τ) (pderiv k X^α) · a τ · eval (v τ) (F τ k) = a τ · eval (v τ) (∑_k pderiv k X^α · F τ k)`; expand the
last polynomial in monomials (`MvPolynomial.eval_eq`), all of weight `< wt α ≤ n`, hence in `weightedIndices n` (exponents `≤ n`); integrate
back (`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`-type, the derivative continuous). Source: `06-additive.tex:1162–1176`. -/
theorem monomialFlow_integral {n : ℕ} {a : ℝ → ℂ} {v : ℝ → Fin n → ℂ}
    {F : ℝ → Fin n → MvPolynomial (Fin n) ℂ}
    (ha : ContinuousOn a (Icc 0 1)) (hv : ∀ k, ContinuousOn (fun t => v t k) (Icc 0 1))
    (hFc : ∀ k β, ContinuousOn (fun t => (F t k).coeff β) (Icc 0 1))
    (hFw : ∀ t k β, (F t k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1)
    (hrec : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      v τ k = v 0 k + ∫ t in (0 : ℝ)..τ, a t * MvPolynomial.eval (v t) (F t k)) :
    (∀ t α β, monomialFlowMatrix (F t) α β ≠ 0 → indexWeight β < indexWeight α) ∧
    ∀ α ∈ weightedIndices n, ∀ τ ∈ Icc (0 : ℝ) 1,
      MvPolynomial.eval (v τ) (MvPolynomial.monomial α (1 : ℂ)) =
        MvPolynomial.eval (v 0) (MvPolynomial.monomial α (1 : ℂ)) +
          ∫ t in (0 : ℝ)..τ, a t * ∑ β ∈ weightedIndices n,
            monomialFlowMatrix (F t) α β * MvPolynomial.eval (v t) (MvPolynomial.monomial β (1 : ℂ)) := by
  refine ⟨fun t α β h => monomialFlowMatrix_weight_lt (hFw t) h, ?_⟩
  intro α hα τ hτ
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) τ,
      HasDerivAt (fun t => MvPolynomial.eval (v t) (MvPolynomial.monomial α (1 : ℂ)))
        (a x * ∑ β ∈ weightedIndices n,
          monomialFlowMatrix (F x) α β *
            MvPolynomial.eval (v x) (MvPolynomial.monomial β (1 : ℂ))) x := by
    intro x hx
    exact hasDerivAt_monomial_eval ha hv hFc hFw hrec hα ⟨hx.1, lt_of_lt_of_le hx.2 hτ.2⟩
  have hfcont : ContinuousOn
      (fun t => MvPolynomial.eval (v t) (MvPolynomial.monomial α (1 : ℂ)))
      (Icc (0 : ℝ) τ) :=
    (continuousOn_eval_monomial hv α).mono (Icc_subset_Icc le_rfl hτ.2)
  have hgcont : ContinuousOn (fun t => a t * ∑ β ∈ weightedIndices n,
      monomialFlowMatrix (F t) α β *
        MvPolynomial.eval (v t) (MvPolynomial.monomial β (1 : ℂ)))
      (Icc (0 : ℝ) τ) :=
    (ha.mul (continuousOn_finsetSum (weightedIndices n) fun β _ =>
      (continuousOn_monomialFlowEntry hFc α β).mul
        (continuousOn_eval_monomial hv β))).mono (Icc_subset_Icc le_rfl hτ.2)
  have hint : IntervalIntegrable (fun t => a t * ∑ β ∈ weightedIndices n,
      monomialFlowMatrix (F t) α β *
        MvPolynomial.eval (v t) (MvPolynomial.monomial β (1 : ℂ))) volume 0 τ :=
    hgcont.intervalIntegrable_of_Icc hτ.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hfcont hderiv hint
  rw [hFTC]
  exact eq_add_of_sub_eq' rfl

end Hilbert16.AdditiveB
