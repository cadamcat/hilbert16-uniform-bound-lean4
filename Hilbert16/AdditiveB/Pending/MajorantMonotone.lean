import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.PrimitiveModels
/-! # The composition and drift majorants grow with the majorants and the cutoff -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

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

private theorem realFastPolynomial_coeff_mono {n : ℕ} {N N' : ℕ} (hN : N ≤ N')
    (c c' : (Fin n → ℕ) → ℝ) (hc : ∀ ν, 0 ≤ c ν) (hcc' : ∀ ν, c ν ≤ c' ν)
    (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m ≤ (realFastPolynomial N' c').coeff m := by
  rw [realFastPolynomial_coeff, realFastPolynomial_coeff]
  split_ifs with h1 h2
  · exact hcc' _
  · omega
  · exact (hc (fun i => m i)).trans (hcc' (fun i => m i))
  · exact le_rfl

private theorem coeff_mul_nonneg {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hP p.1) (hQ p.2)

private theorem coeff_mul_mono {n : ℕ} (P P' Q Q' : MvPolynomial (Fin n) ℝ)
    (hP : ∀ m, 0 ≤ P.coeff m) (hP' : ∀ m, P.coeff m ≤ P'.coeff m)
    (hQ : ∀ m, 0 ≤ Q.coeff m) (hQ' : ∀ m, Q.coeff m ≤ Q'.coeff m) (m : Fin n →₀ ℕ) :
    (P * Q).coeff m ≤ (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_le_sum
  intro p hp
  exact mul_le_mul (hP' p.1) (hQ' p.2) (hQ p.2) (le_trans (hP p.1) (hP' p.1))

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

private theorem coeff_pow_mono {n : ℕ} (T T' : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (hTT' : ∀ m, T.coeff m ≤ T'.coeff m)
    (k : ℕ) (m : Fin n →₀ ℕ) :
    (T ^ k).coeff m ≤ (T' ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_mono (T ^ k) (T' ^ k) T T' (fun m => coeff_pow_nonneg T hT k m) ih hT hTT' m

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

private lemma residualCauchyConstant_nonneg (S : AdditiveBSpec) :
    0 ≤ residualCauchyConstant S := by
  dsimp [residualCauchyConstant]
  positivity

private lemma residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  dsimp [residualFieldMajorant]
  split_ifs with h
  · exact le_rfl
  · have hb : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hcc : 0 ≤ residualCauchyConstant S := residualCauchyConstant_nonneg S
    have hpr : 0 ≤ S.profileRadius := S.profileRadius_positive.le
    have hsr : 0 ≤ S.stateRadius := S.stateRadius_positive.le
    positivity

private theorem eval₂_last_realFastPolynomial_coeff_mono {n : ℕ} {N N' : ℕ} (hN : N ≤ N')
    (F_coeff : (Fin (n + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F_coeff α)
    (T T' : MvPolynomial (Fin n) ℝ)
    (hT : ∀ m, 0 ≤ T.coeff m) (hTT' : ∀ m, T.coeff m ≤ T'.coeff m)
    (m : Fin n →₀ ℕ) :
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T))
      (realFastPolynomial N F_coeff)).coeff m ≤
    ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T'))
      (realFastPolynomial N' F_coeff)).coeff m := by
  classical
  let I_N : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let I_N' : Finset (Fin (n + 1) → Fin (N' + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N' + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N')
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let e' (v : Fin (n + 1) → Fin (N' + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let g (P : MvPolynomial (Fin n) ℝ) : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let term (w : Fin (n + 1) → ℕ) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
    let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => w (Fin.castSucc i))
    if f ≤ m then F_coeff w * (P ^ (w (Fin.last n))).coeff (m - f) else 0
  have h_eval (P : MvPolynomial (Fin n) ℝ) (K : ℕ) (IK : Finset (Fin (n + 1) → Fin (K + 1)))
      (eK : (Fin (n + 1) → Fin (K + 1)) → Fin (n + 1) →₀ ℕ)
      (heK : ∀ v, eK v = Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) :
      ((MvPolynomial.eval₂Hom MvPolynomial.C (g P))
        (∑ v ∈ IK, MvPolynomial.monomial (eK v) (F_coeff (fun i => (v i).val)))).coeff m =
      ∑ v ∈ IK, term (fun i => (v i).val) P := by
    rw [map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [heK v, eval₂_last_monomial P (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))]
    have he_coord (i : Fin (n + 1)) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) i = (v i).val := by
      simp [Finsupp.equivFunOnFinite]
    have he_cast (i : Fin n) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) (Fin.castSucc i) = (v (Fin.castSucc i)).val :=
      he_coord (Fin.castSucc i)
    have he_last :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) (Fin.last n) = (v (Fin.last n)).val :=
      he_coord (Fin.last n)
    have hf_eq : (fun i => (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) (Fin.castSucc i)) =
        fun i => (v (Fin.castSucc i)).val := funext he_cast
    rw [hf_eq, he_last]
    rw [MvPolynomial.coeff_monomial_mul']
  let ι : (Fin (n + 1) → Fin (N + 1)) → (Fin (n + 1) → Fin (N' + 1)) :=
    fun v i => ⟨(v i).val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ (v i).isLt).trans hN)⟩
  have hι_inj : Function.Injective ι := by
    intro v₁ v₂ h
    funext i
    apply Fin.ext
    have hi := congrFun h i
    exact Fin.mk.inj_iff.mp hi
  have hι_mem : ∀ v ∈ I_N, ι v ∈ I_N' := by
    intro v hv
    simp only [I_N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [I_N', Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : (∑ i, ((ι v) i).val) = ∑ i, (v i).val := rfl
    rw [hsum]
    exact hv.trans hN
  have h_pointwise : ∀ v ∈ I_N, term (fun i => (v i).val) T ≤ term (fun i => ((ι v) i).val) T' := by
    intro v hv
    change term (fun i => (v i).val) T ≤ term (fun i => (v i).val) T'
    dsimp [term]
    split_ifs with hf
    · exact mul_le_mul_of_nonneg_left (coeff_pow_mono T T' hT hTT' _ _) (hF _)
    · exact le_rfl
  have h_subset : I_N.map ⟨ι, hι_inj⟩ ⊆ I_N' := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact hι_mem v hv
  have h_nonneg' : ∀ w ∈ I_N', 0 ≤ term (fun i => (w i).val) T' := by
    intro w hw
    dsimp [term]
    split_ifs with hf
    · have hT'_nonneg (m : Fin n →₀ ℕ) : 0 ≤ T'.coeff m := (hT m).trans (hTT' m)
      exact mul_nonneg (hF _) (coeff_pow_nonneg T' hT'_nonneg _ _)
    · exact le_rfl
  change ((MvPolynomial.eval₂Hom MvPolynomial.C (g T))
      (∑ v ∈ I_N, MvPolynomial.monomial (e v) (F_coeff (fun i => (v i).val)))).coeff m ≤
    ((MvPolynomial.eval₂Hom MvPolynomial.C (g T'))
      (∑ v ∈ I_N', MvPolynomial.monomial (e' v) (F_coeff (fun i => (v i).val)))).coeff m
  rw [h_eval T N I_N e (fun _ => rfl)]
  rw [h_eval T' N' I_N' e' (fun _ => rfl)]
  calc
    ∑ v ∈ I_N, term (fun i => (v i).val) T ≤
        ∑ v ∈ I_N, term (fun i => ((ι v) i).val) T' :=
      Finset.sum_le_sum h_pointwise
    _ = ∑ w ∈ I_N.map ⟨ι, hι_inj⟩, term (fun i => (w i).val) T' := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ w ∈ I_N', term (fun i => (w i).val) T' :=
      Finset.sum_le_sum_of_subset_of_nonneg h_subset (fun w hw _ => h_nonneg' w hw)

/- Proof sketch. Coefficientwise order of real polynomials with nonnegative coefficients:
`realFastPolynomial N β ≤ realFastPolynomial N' β'` coefficientwise when `N ≤ N'` and
`0 ≤ β ≤ β'` (the coefficient at `a` is `β a` or `0` according to the degree,
`Finsupp.equivFunOnFinite`), the same for the field majorant (`0 ≤ residualFieldMajorant`, from
`S.field.bound_positive` and the positive radii). Products and substitution of the last variable
are monotone for nonnegative coefficients (expand as in `norm_coeff_eval₂_le_of_majorant`,
`MvPolynomial.coeff_mul`); apply with `N = additiveFastDegree μ ≤ N'`. -/
/-- Raising the coefficient majorants and the finite cutoff raises the composition and drift
majorants at a fixed index. Source: `06-additive.tex:365–389`. -/
theorem residual_majorants_mono (S : AdditiveBSpec) (β β' βc βc' : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (hββ' : ∀ ν, β ν ≤ β' ν) (hβc : ∀ ν, 0 ≤ βc ν)
    (hβcβc' : ∀ ν, βc ν ≤ βc' ν) (μ : AdditiveFastIndex S) (N : ℕ)
    (hN : additiveFastDegree μ ≤ N) :
    residualCompositionMajorant S β μ ≤
        ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β')) (realFastPolynomial N (residualFieldMajorant S))).coeff
          (Finsupp.equivFunOnFinite.symm μ) ∧
      residualDriftMajorant S β βc μ ≤
        (realFastPolynomial N β' * realFastPolynomial N βc').coeff
          (Finsupp.equivFunOnFinite.symm μ) := by
  let N₀ := additiveFastDegree μ
  have h_comp : residualCompositionMajorant S β μ ≤
      ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
        else realFastPolynomial N β')) (realFastPolynomial N (residualFieldMajorant S))).coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
    dsimp [residualCompositionMajorant]
    exact eval₂_last_realFastPolynomial_coeff_mono hN (residualFieldMajorant S)
      (residualFieldMajorant_nonneg S)
      (realFastPolynomial N₀ β) (realFastPolynomial N β')
      (realFastPolynomial_coeff_nonneg N₀ β hβ)
      (realFastPolynomial_coeff_mono hN β β' hβ hββ')
      (Finsupp.equivFunOnFinite.symm μ)
  have h_drift : residualDriftMajorant S β βc μ ≤
      (realFastPolynomial N β' * realFastPolynomial N βc').coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
    dsimp [residualDriftMajorant]
    exact coeff_mul_mono (realFastPolynomial N₀ β) (realFastPolynomial N β')
      (realFastPolynomial N₀ βc) (realFastPolynomial N βc')
      (realFastPolynomial_coeff_nonneg N₀ β hβ)
      (realFastPolynomial_coeff_mono hN β β' hβ hββ')
      (realFastPolynomial_coeff_nonneg N₀ βc hβc)
      (realFastPolynomial_coeff_mono hN βc βc' hβc hβcβc')
      (Finsupp.equivFunOnFinite.symm μ)
  exact ⟨h_comp, h_drift⟩

end Hilbert16.AdditiveB
