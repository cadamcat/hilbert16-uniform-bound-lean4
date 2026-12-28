import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.MajorantEvalClosed
import Hilbert16.AdditiveB.Pending.MajorantEvalSum
import Hilbert16.AdditiveB.Pending.MajorantMonotone
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.PrimitiveModels
/-! # Fixed-right sums of the recursive majorant converge on one fast radius -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The proof of `residual_row_sums` (same file layout) with the two sides
interchanged: left parts ↔ right parts, `e` on the right variables and `y` on the left ones,
`φ := (1 - c y/ρ)⁻¹ ^ L - 1` (`L = S.left.count`), the pure column `Fin.append m 0`, blocks
`{μ : right part ≤ n}`, `hJcol`, `hccol`. The second components vanish on the pure column
(balanced needs positive right charge, equal to the left charge). -/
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

private theorem compPoly_coeff_nonneg (S : AdditiveBSpec) (N : ℕ) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (m : Fin (S.left.count + S.right.count) →₀ ℕ) :
    0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β))
      (realFastPolynomial N (residualFieldMajorant S))).coeff m := by
  classical
  let n := S.left.count + S.right.count
  let I_N : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let g (P : MvPolynomial (Fin n) ℝ) : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let term (w : Fin (n + 1) → ℕ) (P : MvPolynomial (Fin n) ℝ) : ℝ :=
    let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => w (Fin.castSucc i))
    if f ≤ m then residualFieldMajorant S w * (P ^ (w (Fin.last n))).coeff (m - f) else 0
  have h_eval (P : MvPolynomial (Fin n) ℝ) :
      ((MvPolynomial.eval₂Hom MvPolynomial.C (g P))
        (∑ v ∈ I_N, MvPolynomial.monomial (e v) (residualFieldMajorant S (fun i => (v i).val)))).coeff m =
      ∑ v ∈ I_N, term (fun i => (v i).val) P := by
    rw [map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [eval₂_last_monomial P (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))]
    have he_coord (i : Fin (n + 1)) :
        (Finsupp.equivFunOnFinite.symm (fun i => (v i).val)) i = (v i).val := by
      simp [Finsupp.equivFunOnFinite]
    have he_cast' : (fun i : Fin n => (Finsupp.equivFunOnFinite.symm (fun i => (v i).val) : Fin (n + 1) →₀ ℕ) (Fin.castSucc i)) =
        fun i => (v (Fin.castSucc i)).val := funext fun i => he_coord (Fin.castSucc i)
    have he_last : (Finsupp.equivFunOnFinite.symm (fun i : Fin (n + 1) => (v i).val) : Fin (n + 1) →₀ ℕ) (Fin.last n) =
        (v (Fin.last n)).val := he_coord (Fin.last n)
    rw [he_cast', he_last]
    dsimp [term]
    rw [MvPolynomial.coeff_monomial_mul']
  change 0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C (g (realFastPolynomial N β)))
      (∑ v ∈ I_N, MvPolynomial.monomial (e v) (residualFieldMajorant S (fun i => (v i).val)))).coeff m
  rw [h_eval (realFastPolynomial N β)]
  apply Finset.sum_nonneg
  intro v hv
  dsimp [term]
  split_ifs with hf
  · refine mul_nonneg (residualFieldMajorant_nonneg S _) ?_
    refine coeff_pow_nonneg _ ?_ _ _
    intro a
    exact realFastPolynomial_coeff_nonneg N β hβ a
  · exact le_rfl

private lemma residualCompositionMajorant_nonneg (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualCompositionMajorant S β μ :=
  compPoly_coeff_nonneg S (additiveFastDegree μ) β hβ (Finsupp.equivFunOnFinite.symm μ)

private lemma residualRecursiveBound_nonneg (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (μ : AdditiveFastIndex S) :
    0 ≤ (residualRecursiveBound S J cauchy μ).1 ∧ 0 ≤ (residualRecursiveBound S J cauchy μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
    let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
    let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
    have hβ : ∀ ν, 0 ≤ β ν := by
      intro ν
      dsimp [β]
      split_ifs with h
      · exact (ih ν h).1
      · exact le_rfl
    have hβc : ∀ ν, 0 ≤ βc ν := by
      intro ν
      dsimp [βc]
      split_ifs with h
      · exact (ih ν h).2
      · exact le_rfl
    have hcomp : 0 ≤ residualCompositionMajorant S β μ :=
      residualCompositionMajorant_nonneg S β hβ μ
    have hdrift : 0 ≤ residualDriftMajorant S β βc μ := by
      dsimp [residualDriftMajorant]
      refine coeff_mul_nonneg _ _ ?_ ?_ _
      · intro a; exact realFastPolynomial_coeff_nonneg _ β hβ a
      · intro a; exact realFastPolynomial_coeff_nonneg _ βc hβc a
    rw [residualRecursiveBound, WellFounded.fix_eq]
    dsimp only
    constructor
    · split_ifs with h
      · exact mul_nonneg (hJ μ) (add_nonneg hcomp (mul_nonneg (hc μ) hdrift))
      · exact le_rfl
    · split_ifs with h
      · exact hcomp
      · exact le_rfl

private lemma realFastPolynomial_zero {n : ℕ} (N : ℕ) :
    realFastPolynomial N (fun _ : Fin n → ℕ => (0 : ℝ)) = 0 := by
  dsimp [realFastPolynomial]
  simp only [MvPolynomial.monomial_zero, Finset.sum_const_zero]

private lemma residualDriftMajorant_zero (S : AdditiveBSpec) (β : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β (fun _ => 0) μ = 0 := by
  dsimp [residualDriftMajorant]
  rw [realFastPolynomial_zero, mul_zero]
  rfl

private lemma residualRecursiveBound_snd_of_right_zero (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualRightPart μ = 0) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  classical
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have hcharge : additiveRightCharge S μ = 0 := by
    dsimp [additiveRightCharge]
    have hcoord (j : Fin S.right.count) : μ (Fin.natAdd S.left.count j) = 0 := congrFun hμ j
    simp [hcoord]
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    rintro ⟨himbal, hleft⟩
    dsimp [additiveImbalance] at himbal
    rw [hcharge] at himbal
    have heq : (0 : ℤ) = (additiveLeftCharge S μ : ℤ) := sub_eq_zero.mp himbal
    have : additiveLeftCharge S μ = 0 := Nat.cast_injective heq.symm
    rw [this] at hleft
    exact lt_irrefl 0 hleft
  simp [hcond]

private lemma residualRightPart_le_of_lt {S : AdditiveBSpec} {μ ν : AdditiveFastIndex S}
    (h : ν < μ) :
    residualRightPart ν ≤ residualRightPart μ := fun j => (h.le (Fin.natAdd S.left.count j))

private lemma residualLeftPart_le_of_lt {S : AdditiveBSpec} {μ ν : AdditiveFastIndex S}
    (h : ν < μ) :
    residualLeftPart ν ≤ residualLeftPart μ := fun i => (h.le (Fin.castAdd S.right.count i))

private lemma residualRightPart_of_lt {S : AdditiveBSpec} {μ ν : AdditiveFastIndex S}
    (hμ : residualRightPart μ = 0) (h : ν < μ) :
    residualRightPart ν = 0 := by
  ext j
  dsimp [residualRightPart]
  have hle := h.le (Fin.natAdd S.left.count j)
  have heq : μ (Fin.natAdd S.left.count j) = 0 := congrFun hμ j
  exact Nat.le_zero.mp (heq ▸ hle)

private lemma residualRightPart_append {S : AdditiveBSpec} (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    residualRightPart (Fin.append m n) = n := by
  ext j
  dsimp [residualRightPart]
  rw [Fin.append_right]

private lemma residualLeftPart_append {S : AdditiveBSpec} (m : Fin S.left.count → ℕ)
    (n : Fin S.right.count → ℕ) :
    residualLeftPart (Fin.append m n) = m := by
  ext i
  dsimp [residualLeftPart]
  rw [Fin.append_left]

private lemma summable_snd_col (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (y : ℝ) (n : Fin S.right.count → ℕ) :
    Summable (fun m : Fin S.left.count → ℕ =>
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).2) := by
  classical
  let K := ∑ j, S.right.weight j * n j
  let s : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  refine summable_of_hasFiniteSupport ?_
  refine Set.Finite.subset (Finset.finite_toSet s) ?_
  intro m hm
  by_contra hnot
  have hms : m ∉ s := fun hmem => hnot (Finset.mem_coe.mpr hmem)
  rw [Fintype.mem_piFinset] at hms
  push Not at hms
  rcases hms with ⟨i, hi⟩
  rw [Finset.mem_Iic] at hi
  have hi_gt : K < m i := by omega
  have hpos : 0 < S.left.weight i := S.left.positive i
  have hle : m i ≤ S.left.weight i * m i := by
    have h1 : 1 ≤ S.left.weight i := hpos
    calc m i = 1 * m i := by rw [one_mul]
      _ ≤ S.left.weight i * m i := Nat.mul_le_mul_right (m i) h1
  have hsum_le : S.left.weight i * m i ≤ ∑ i', S.left.weight i' * m i' :=
    Finset.single_le_sum (f := fun i' => S.left.weight i' * m i') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hleft_gt : K < ∑ i', S.left.weight i' * m i' :=
    hi_gt.trans_le (hle.trans hsum_le)
  have hright_charge : additiveRightCharge S (Fin.append m n) = K := by
    dsimp [additiveRightCharge, K]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [Fin.append_right]
  have hleft_charge : additiveLeftCharge S (Fin.append m n) = ∑ i', S.left.weight i' * m i' := by
    dsimp [additiveLeftCharge]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [Fin.append_left]
  have himbal : additiveImbalance S (Fin.append m n) ≠ 0 := by
    dsimp [additiveImbalance]
    rw [hright_charge, hleft_charge]
    intro heq
    have : (K : ℤ) = ((∑ i', S.left.weight i' * m i' : ℕ) : ℤ) := by linarith
    exact (ne_of_lt hleft_gt) (Nat.cast_injective this)
  have hsnd_zero : (residualRecursiveBound S J cauchy (Fin.append m n)).2 = 0 := by
    rw [residualRecursiveBound, WellFounded.fix_eq]
    dsimp only
    have hcond : ¬(additiveImbalance S (Fin.append m n) = 0 ∧ 0 < additiveLeftCharge S (Fin.append m n)) := by
      intro h
      exact himbal h.1
    simp [hcond]
  apply hm
  dsimp [Function.support]
  rw [hsnd_zero, mul_zero]

private lemma residualRecursiveBound_pure_col_snd (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (m : Fin S.left.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append m 0)).2 = 0 := by
  have hright_charge : additiveRightCharge S (Fin.append m 0) = 0 := by
    dsimp [additiveRightCharge]
    have : (fun j : Fin S.right.count => S.right.weight j * (Fin.append m 0) (Fin.natAdd S.left.count j)) = fun _ => 0 := by
      funext j
      rw [Fin.append_right]
      simp
    rw [this, Finset.sum_const_zero]
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have hcond : ¬(additiveImbalance S (Fin.append m 0) = 0 ∧ 0 < additiveLeftCharge S (Fin.append m 0)) := by
    rintro ⟨himbal, hcharge⟩
    dsimp [additiveImbalance] at himbal
    rw [hright_charge] at himbal
    have heq : (0 : ℤ) = (additiveLeftCharge S (Fin.append m 0) : ℤ) := sub_eq_zero.mp himbal
    have hzero : additiveLeftCharge S (Fin.append m 0) = 0 := Nat.cast_injective heq.symm
    rw [hzero] at hcharge
    exact (lt_irrefl 0) hcharge
  simp [hcond]

open Classical in
private lemma residualRecursiveBound_pure_col_fst_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (m : Fin S.left.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
      C₀ * residualCompositionMajorant S
        (fun ν => if ν < Fin.append m 0 then (residualRecursiveBound S J cauchy ν).1 else 0)
        (Fin.append m 0) := by
  classical
  let μ : AdditiveFastIndex S := Fin.append m 0
  have hμ_right : residualRightPart μ = 0 := by
    ext j
    dsimp [residualRightPart, μ]
    rw [Fin.append_right]
    rfl
  let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
  let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
  have hβ_eq : β = fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0 := rfl
  have hβc_zero : βc = fun _ => 0 := by
    funext ν
    dsimp [βc]
    split_ifs with hν
    · have hν_right : residualRightPart ν = 0 := residualRightPart_of_lt hμ_right hν
      exact residualRecursiveBound_snd_of_right_zero S J cauchy ν hν_right
    · rfl
  have hdrift : residualDriftMajorant S β βc μ = 0 := by
    rw [hβc_zero]
    exact residualDriftMajorant_zero S β μ
  have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
    intro ν
    dsimp [β]
    split_ifs with hν
    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
    · exact le_rfl
  have hcomp_nonneg : 0 ≤ residualCompositionMajorant S β μ :=
    residualCompositionMajorant_nonneg S β hβ_nonneg μ
  have hbound_eq := WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let b : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let bc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S b μ + cauchy μ * residualDriftMajorant S b bc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S b μ else 0)) μ
  have hfst : (residualRecursiveBound S J cauchy μ).1 =
      if additiveImbalance S μ ≠ 0 then
        J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
      else 0 := congrArg Prod.fst hbound_eq
  rw [hfst]
  rw [hdrift, mul_zero, add_zero]
  rw [hβ_eq]
  split_ifs with h_imbal
  · exact mul_le_mul (hJpure μ hμ_right) le_rfl (hβ_eq ▸ hcomp_nonneg) hC₀
  · exact mul_nonneg hC₀ (hβ_eq ▸ hcomp_nonneg)

private lemma residualRecursiveBound_zero_fst (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) :
    (residualRecursiveBound S J cauchy (Fin.append 0 0)).1 = 0 := by
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  have himbal : additiveImbalance S (Fin.append 0 0) = 0 := by
    dsimp [additiveImbalance, additiveRightCharge, additiveLeftCharge]
    have h1 : (fun j : Fin S.right.count => S.right.weight j * (Fin.append 0 0) (Fin.natAdd S.left.count j)) = fun _ => 0 := by
      funext j; rw [Fin.append_right]; simp
    have h2 : (fun i : Fin S.left.count => S.left.weight i * (Fin.append 0 0) (Fin.castAdd S.right.count i)) = fun _ => 0 := by
      funext i; rw [Fin.append_left]; simp
    rw [h1, h2, Finset.sum_const_zero, Finset.sum_const_zero]
    rfl
  simp [himbal]

private lemma additiveFastDegree_pure_col (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) :
    additiveFastDegree (Fin.append m (0 : Fin S.right.count → ℕ)) = ∑ i, m i := by
  dsimp [additiveFastDegree]
  rw [Fin.sum_univ_add]
  have hleft : ∑ i : Fin S.left.count, (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.castAdd S.right.count i)) = ∑ i, m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left]
  have hright : ∑ j : Fin S.right.count, (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.natAdd S.left.count j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Fin.append_right]
    rfl
  rw [hleft, hright, add_zero]

private lemma additiveFastDegree_lt_of_lt {k : ℕ} {ν μ : Fin k → ℕ} (h : ν < μ) :
    additiveFastDegree ν < additiveFastDegree μ := by
  dsimp [additiveFastDegree]
  have hle : ∀ i, ν i ≤ μ i := fun i => h.le i
  have hne : ∃ i, ν i < μ i := by
    by_contra hnot
    push Not at hnot
    have heq : ν = μ := funext fun i => le_antisymm (hle i) (hnot i)
    exact h.ne heq
  rcases hne with ⟨i, hi⟩
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩

private lemma cauchy_constant_pos (S : AdditiveBSpec) :
    0 < residualCauchyConstant S := by
  dsimp [residualCauchyConstant]
  have : 0 < (S.left.count + S.right.count + 1 : ℝ) := by positivity
  positivity

private lemma pure_col_phi_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    0 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1 := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by
    linarith
  have hsub_le_one : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by
    have : 0 ≤ residualCauchyConstant S * y / S.profileRadius := div_nonneg (mul_nonneg hc.le hy) hρ.le
    linarith
  have hinv_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    one_le_inv₀ hsub_pos |>.mpr hsub_le_one
  have hpow_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count :=
    one_le_pow₀ hinv_ge_one
  linarith

private lemma pure_col_hZc (S : AdditiveBSpec) (C₀ y : ℝ) (hC₀ : 0 ≤ C₀) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) ≤
      S.stateRadius := by
  have hc := cauchy_constant_pos S
  have hphi := pure_col_phi_nonneg S y hy hyc
  have hB := S.field.bound_positive.le
  have hsmall' : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
      residualCauchyConstant S ≤ S.stateRadius :=
    (le_div_iff₀ hc).mp hsmall
  have hterm_nonneg : 0 ≤ C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
      residualCauchyConstant S := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hC₀ hB) hphi) hc.le
  calc 2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) =
      4 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
        residualCauchyConstant S) := by ring
    _ ≤ 8 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
        residualCauchyConstant S) := by linarith
    _ = 8 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
        residualCauchyConstant S := by ring
    _ ≤ S.stateRadius := hsmall'

private lemma pure_col_weights_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (j : Fin (S.left.count + S.right.count)) :
    0 ≤ Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) j := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact hy
  · rw [Fin.append_right]
    exact le_rfl

private lemma pure_col_weights_cauchy_le (S : AdditiveBSpec) (y : ℝ)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (j : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) j ≤ S.profileRadius := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact hyc
  · rw [Fin.append_right]
    dsimp
    rw [mul_zero]
    exact S.profileRadius_positive.le

private lemma prod_one_sub_pure_col_weights (S : AdditiveBSpec) (y : ℝ) :
    ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) j) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count := by
    have : ∀ i : Fin S.left.count,
        (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ =
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
      intro i
      rw [Fin.append_left]
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hright : ∏ j : Fin S.right.count,
      (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ = 1 := by
    have : ∀ j : Fin S.right.count,
        (1 - residualCauchyConstant S * (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ = 1 := by
      intro j
      rw [Fin.append_right]
      dsimp
      rw [mul_zero, zero_div, sub_zero, inv_one]
    simp_rw [this, Finset.prod_const_one]
  rw [hleft, hright, mul_one]

private lemma pure_col_weights_prod_eq_zero (S : AdditiveBSpec) (y : ℝ) (μ : AdditiveFastIndex S)
    (hμ : residualRightPart μ ≠ 0) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) i) ^ μ i = 0 := by
  rw [Fin.prod_univ_add]
  have : ∃ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hμ
    ext j
    exact hzero j
  rcases this with ⟨j, hj⟩
  have hzero_j : (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) ^ μ (Fin.natAdd S.left.count j) = 0 := by
    rw [Fin.append_right]
    exact zero_pow hj
  have hright : ∏ j' : Fin S.right.count,
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j')) ^ μ (Fin.natAdd S.left.count j') = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero_j
  rw [hright, mul_zero]

private lemma pure_col_weights_prod_eq_pow_sum (S : AdditiveBSpec) (y : ℝ) (m : Fin S.left.count → ℕ) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) i) ^ (Fin.append m (0 : Fin S.right.count → ℕ) i) =
    y ^ (∑ i, m i) := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) ^
        (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.castAdd S.right.count i)) =
      y ^ (∑ i, m i) := by
    have : ∀ i : Fin S.left.count,
        (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.castAdd S.right.count i)) ^
          (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.castAdd S.right.count i)) = y ^ m i := by
      intro i
      rw [Fin.append_left, Fin.append_left]
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ m y
  have hright : ∏ j : Fin S.right.count,
      (Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ) (Fin.natAdd S.left.count j)) ^
        (Fin.append m (0 : Fin S.right.count → ℕ) (Fin.natAdd S.left.count j)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fin.append_right, Fin.append_right]
    exact pow_zero 0
  rw [hleft, hright, mul_one]

private lemma eval_realFastPolynomial_eq {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) (w : Fin n → ℝ) :
    MvPolynomial.eval w (realFastPolynomial N c) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => (∑ i, (μ i).val) ≤ N),
        c (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val := by
  dsimp [realFastPolynomial]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (w i))]
  rfl

private lemma fin_append_zero_eq {k l : ℕ}
    (μ : Fin (k + l) → ℕ)
    (hright : ∀ j : Fin l, μ (Fin.natAdd k j) = 0) :
    μ = Fin.append (fun i => μ (Fin.castAdd l i)) (0 : Fin l → ℕ) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · rw [Fin.append_left]
  · rw [Fin.append_right]
    exact hright j

private lemma append_zero_injective {k l : ℕ} :
    Function.Injective (fun m : Fin k → ℕ => Fin.append m (0 : Fin l → ℕ)) := by
  intro m₁ m₂ heq
  ext i
  have := congrFun heq (Fin.castAdd l i)
  dsimp only at this
  rw [Fin.append_left, Fin.append_left] at this
  exact this

open Classical in
private lemma pure_col_sum_degree_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    ∀ L : ℕ, ∀ u : Finset (Fin S.left.count → ℕ),
      (∀ m ∈ u, ∑ i, m i ≤ L) →
      ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  intro L
  induction L with
  | zero =>
    intro u hu
    have hu_zero : ∀ m ∈ u, m = 0 := by
      intro m hm
      have hle := hu m hm
      ext i
      have hsingle : m i ≤ ∑ j, m j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.le_zero.mp (hsingle.trans hle)
    have hsum_le : ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤ 0 := by
      calc ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 =
          ∑ m ∈ u, 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hu_zero m hm]
            rw [residualRecursiveBound_zero_fst, mul_zero]
        _ = 0 := Finset.sum_const_zero
        _ ≤ 0 := le_rfl
    have hphi := pure_col_phi_nonneg S y hy.le hyc
    have hB := S.field.bound_positive.le
    have hZ_nonneg : 0 ≤ 2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀) hB) hphi
    exact hsum_le.trans hZ_nonneg
  | succ L ih =>
    intro u hu
    let Z := 2 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)
    let w : Fin (S.left.count + S.right.count) → ℝ :=
      Fin.append (fun _ => y) (0 : Fin S.right.count → ℝ)
    let β' : AdditiveFastIndex S → ℝ := fun ν =>
      if residualRightPart ν = 0 ∧ additiveFastDegree ν ≤ L then
        (residualRecursiveBound S J cauchy ν).1 else 0
    have hβ'_nonneg : ∀ ν, 0 ≤ β' ν := by
      intro ν
      dsimp [β']
      split_ifs
      · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
      · exact le_rfl
    let P : MvPolynomial (Fin (S.left.count + S.right.count)) ℝ :=
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
        else realFastPolynomial (L + 1) β')) (realFastPolynomial (L + 1) (residualFieldMajorant S))
    have hP_nonneg : ∀ a, 0 ≤ P.coeff a := fun a =>
      compPoly_coeff_nonneg S (L + 1) β' hβ'_nonneg a
    have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius :=
      pure_col_hZc S C₀ y hC₀ hy.le hyc hsmall
    have hw_nonneg := pure_col_weights_nonneg S y hy.le
    have hwc := pure_col_weights_cauchy_le S y hyc
    have hZ : MvPolynomial.eval w (realFastPolynomial (L + 1) β') ≤ Z := by
      rw [eval_realFastPolynomial_eq]
      let I : Finset (Fin (S.left.count + S.right.count) → Fin (L + 2)) :=
        (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 2))).filter
          (fun μ => (∑ i, (μ i).val) ≤ L + 1)
      let s_pure : Finset (Fin (S.left.count + S.right.count) → Fin (L + 2)) :=
        I.filter (fun μ => residualRightPart (fun i => (μ i).val) = 0 ∧
          (∑ i, residualLeftPart (fun i => (μ i).val) i) ≤ L)
      have h_subset : ∑ μ ∈ I, β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
          ∑ μ ∈ s_pure, β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro μ hμ hnot
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        have hnot' := hnot hμ
        by_cases hright : residualRightPart (fun i => (μ i).val) = 0
        · let m := residualLeftPart (fun i => (μ i).val)
          have hdeg : L < ∑ i, m i := hnot' hright
          have hext : (fun i => (μ i).val) =
              Fin.append m (0 : Fin S.right.count → ℕ) :=
            fin_append_zero_eq (fun i => (μ i).val) (fun j => congrFun hright j)
          have hdeg_eq : additiveFastDegree (fun i => (μ i).val) =
              ∑ i, m i := by
            rw [hext]
            exact additiveFastDegree_pure_col S m
          dsimp [β']
          have : ¬(residualRightPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L) := by
            intro hcond
            rw [hdeg_eq] at hcond
            omega
          rw [if_neg this, zero_mul]
        · have hprod : ∏ i, w i ^ (μ i).val = 0 :=
            pure_col_weights_prod_eq_zero S y (fun i => (μ i).val) hright
          rw [hprod, mul_zero]
      rw [h_subset]
      let π (μ : Fin (S.left.count + S.right.count) → Fin (L + 2)) : Fin S.left.count → ℕ :=
        residualLeftPart (fun i => (μ i).val)
      let u_pure : Finset (Fin S.left.count → ℕ) := s_pure.image π
      let g (m : Fin S.left.count → ℕ) : ℝ :=
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1
      have h_term (μ : Fin (S.left.count + S.right.count) → Fin (L + 2)) (hμ : μ ∈ s_pure) :
          β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val = g (π μ) := by
        rw [Finset.mem_filter] at hμ
        rcases hμ.2 with ⟨hright, hdeg_le⟩
        let m := residualLeftPart (fun i => (μ i).val)
        have hext : (fun i => (μ i).val) =
            Fin.append m (0 : Fin S.right.count → ℕ) :=
          fin_append_zero_eq (fun i => (μ i).val) (fun j => congrFun hright j)
        have hdeg_eq : additiveFastDegree (fun i => (μ i).val) =
            ∑ i, m i := by
          rw [hext]
          exact additiveFastDegree_pure_col S m
        have hcond : residualRightPart (fun i => (μ i).val) = 0 ∧
            additiveFastDegree (fun i => (μ i).val) ≤ L := ⟨hright, hdeg_eq ▸ hdeg_le⟩
        have hprod : ∏ i, w i ^ (μ i).val = y ^ (∑ i, m i) := by
          calc ∏ i, w i ^ (μ i).val = ∏ i, w i ^ (Fin.append m 0 i) := by
                refine Finset.prod_congr rfl (fun i _ => ?_)
                rw [congrFun hext i]
            _ = y ^ (∑ i, m i) :=
                pure_col_weights_prod_eq_pow_sum S y m
        dsimp [β', g, m, π]
        rw [if_pos hcond, hprod]
        conv_lhs =>
          arg 1
          arg 1
          rw [hext]
        rw [mul_comm]
      have h_inj : ∀ μ₁ ∈ s_pure, ∀ μ₂ ∈ s_pure, π μ₁ = π μ₂ → μ₁ = μ₂ := by
        intro μ₁ hμ₁ μ₂ hμ₂ heq
        rw [Finset.mem_filter] at hμ₁ hμ₂
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · have := congrFun heq i
          dsimp [π, residualLeftPart] at this
          exact this
        · have h1 := congrFun hμ₁.2.1 j
          have h2 := congrFun hμ₂.2.1 j
          dsimp [residualRightPart] at h1 h2
          rw [h1, h2]
      have h_sum_img : ∑ μ ∈ s_pure, β' (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
          ∑ m ∈ u_pure, g m := by
        rw [Finset.sum_congr rfl h_term]
        exact (Finset.sum_image h_inj).symm
      rw [h_sum_img]
      apply ih u_pure
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨μ, hμ, rfl⟩
      rw [Finset.mem_filter] at hμ
      exact hμ.2.2
    have heval_le := eval_residualComposition_le S (L + 1) β' hβ'_nonneg w hw_nonneg hwc Z hZ hZc
    rw [prod_one_sub_pure_col_weights S y] at heval_le
    let s : Finset (Fin (S.left.count + S.right.count) →₀ ℕ) :=
      u.image (fun m => Finsupp.equivFunOnFinite.symm (Fin.append m (0 : Fin S.right.count → ℕ)))
    have hsum_s_le := sum_coeff_mul_le_eval P hP_nonneg w hw_nonneg s
    have hsum_img : ∑ a ∈ s, P.coeff a * ∏ j, w j ^ a j =
        ∑ m ∈ u, P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0)) * y ^ (∑ i, m i) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun m hm => ?_)
        have hprod := pure_col_weights_prod_eq_pow_sum S y m
        have hext (j : Fin (S.left.count + S.right.count)) :
            (Finsupp.equivFunOnFinite.symm (Fin.append m (0 : Fin S.right.count → ℕ))) j = Fin.append m 0 j := by
          simp [Finsupp.equivFunOnFinite]
        simp_rw [hext]
        rw [hprod]
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Finsupp.equivFunOnFinite.symm.injective heq
        exact append_zero_injective h1
    have hterm_le (m : Fin S.left.count → ℕ) (hm : m ∈ u) :
        (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
          C₀ * P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0)) := by
      have h1 := residualRecursiveBound_pure_col_fst_le S J cauchy hJ hc C₀ hC₀ hJpure m
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      let β_m : AdditiveFastIndex S → ℝ :=
        fun ν => if ν < Fin.append m 0 then (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_m_nonneg : ∀ ν, 0 ≤ β_m ν := by
        intro ν
        dsimp [β_m]
        split_ifs with h
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · exact le_rfl
      have hβ_m_le : ∀ ν, β_m ν ≤ β' ν := by
        intro ν
        dsimp [β_m]
        split_ifs with h_lt
        · dsimp [β']
          have hright : residualRightPart (Fin.append m 0) = 0 := by
            ext j; rw [residualRightPart, Fin.append_right]
          have hν_right := residualRightPart_of_lt hright h_lt
          have hdeg_lt := additiveFastDegree_lt_of_lt h_lt
          rw [additiveFastDegree_pure_col S m] at hdeg_lt
          have hdeg_L : additiveFastDegree ν ≤ L := by
            have := hu m hm
            omega
          rw [if_pos ⟨hν_right, hdeg_L⟩]
        · exact hβ'_nonneg ν
      have hmono := (residual_majorants_mono S β_m β' (fun _ => 0) (fun _ => 0)
        hβ_m_nonneg hβ_m_le (fun _ => le_rfl) (fun _ => le_rfl) (Fin.append m 0) (L + 1)
        (by rw [additiveFastDegree_pure_col S m]; exact hu m hm)).1
      exact hmono
    calc ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 =
        ∑ m ∈ u, (residualRecursiveBound S J cauchy (Fin.append m 0)).1 * y ^ (∑ i, m i) := by
          refine Finset.sum_congr rfl (fun m hm => by ring)
      _ ≤ ∑ m ∈ u, (C₀ * P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0))) * y ^ (∑ i, m i) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          refine mul_le_mul_of_nonneg_right (hterm_le m hm) (pow_nonneg hy.le _)
      _ = C₀ * ∑ m ∈ u, P.coeff (Finsupp.equivFunOnFinite.symm (Fin.append m 0)) * y ^ (∑ i, m i) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = C₀ * ∑ a ∈ s, P.coeff a * ∏ j, w j ^ a j := by rw [hsum_img]
      _ ≤ C₀ * MvPolynomial.eval w P := mul_le_mul_of_nonneg_left hsum_s_le hC₀
      _ ≤ C₀ * (2 * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)) :=
          mul_le_mul_of_nonneg_left heval_le hC₀
      _ = Z := by ring

private lemma pure_col_sum_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (u : Finset (Fin S.left.count → ℕ)) :
    ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  let L := ∑ m ∈ u, ∑ i, m i
  have hL : ∀ m ∈ u, ∑ i, m i ≤ L := fun m hm =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
  exact pure_col_sum_degree_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall L u hL

private lemma residual_col_term_nonneg (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (y : ℝ) (hy : 0 ≤ y)
    (n : Fin S.right.count → ℕ) (m : Fin S.left.count → ℕ) :
    0 ≤ y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
  mul_nonneg (pow_nonneg hy _) ((residualRecursiveBound_nonneg S J cauchy hJ hc (Fin.append m n)).1)

private lemma summable_fst_col_of_bound (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (y : ℝ) (hy : 0 ≤ y)
    (n : Fin S.right.count → ℕ) (C : ℝ)
    (hC : ∀ u : Finset (Fin S.left.count → ℕ),
      ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 ≤ C) :
    Summable (fun m : Fin S.left.count → ℕ =>
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) :=
  summable_of_sum_le (fun m => residual_col_term_nonneg S J cauchy hJ hc y hy n m) hC

open Classical in
private lemma residualRecursiveBound_eq (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) :
    residualRecursiveBound S J cauchy μ =
      (if additiveImbalance S μ ≠ 0 then
        J μ * (residualCompositionMajorant S
          (fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0) μ +
          cauchy μ * residualDriftMajorant S
            (fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0)
            (fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0) μ)
      else 0,
      if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        residualCompositionMajorant S
          (fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0) μ else 0) := by
  classical
  exact WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let b : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let bc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S b μ + cauchy μ * residualDriftMajorant S b bc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S b μ else 0)) μ

private lemma residualRecursiveBound_zero_snd (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) :
    (residualRecursiveBound S J cauchy (0 : AdditiveFastIndex S)).2 = 0 := by
  rw [residualRecursiveBound_eq]
  have hcharge : additiveLeftCharge S (0 : AdditiveFastIndex S) = 0 := by
    dsimp [additiveLeftCharge]
    simp [Finset.sum_const_zero]
  simp [hcharge]

private def residualColumnWeights (S : AdditiveBSpec) (y e : ℝ) :
    Fin (S.left.count + S.right.count) → ℝ :=
  Fin.append (fun _ => y) (fun _ => e)

private lemma residualColumnWeights_prod (S : AdditiveBSpec) (y e : ℝ)
    (μ : AdditiveFastIndex S) :
    (∏ i : Fin (S.left.count + S.right.count), residualColumnWeights S y e i ^ μ i) =
      y ^ (∑ i, residualLeftPart μ i) * e ^ (∑ j, residualRightPart μ j) := by
  rw [Fin.prod_univ_add]
  have hleft :
      (∏ i : Fin S.left.count,
        residualColumnWeights S y e (Fin.castAdd S.right.count i) ^ μ (Fin.castAdd S.right.count i)) =
        y ^ (∑ i, residualLeftPart μ i) := by
    have hcoord : ∀ i : Fin S.left.count,
        residualColumnWeights S y e (Fin.castAdd S.right.count i) ^ μ (Fin.castAdd S.right.count i) =
          y ^ residualLeftPart μ i := by
      intro i
      simp [residualColumnWeights, residualLeftPart]
    simp_rw [hcoord]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (residualLeftPart μ) y
  have hright :
      (∏ j : Fin S.right.count,
        residualColumnWeights S y e (Fin.natAdd S.left.count j) ^ μ (Fin.natAdd S.left.count j)) =
        e ^ (∑ j, residualRightPart μ j) := by
    have hcoord : ∀ j : Fin S.right.count,
        residualColumnWeights S y e (Fin.natAdd S.left.count j) ^ μ (Fin.natAdd S.left.count j) =
          e ^ residualRightPart μ j := by
      intro j
      simp [residualColumnWeights, residualRightPart]
    simp_rw [hcoord]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (residualRightPart μ) e
  rw [hleft, hright]

private lemma residualColumnWeights_cauchy_le (S : AdditiveBSpec) (y e : ℝ)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (he0 : 0 ≤ e) (hey : e ≤ y)
    (i : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * residualColumnWeights S y e i ≤ S.profileRadius := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [residualColumnWeights]
    exact hyc
  · simp [residualColumnWeights]
    have hc := cauchy_constant_pos S
    have hec : 0 ≤ 2 * residualCauchyConstant S * e := mul_nonneg (by positivity) he0
    nlinarith [hyc]

private lemma residualColumnPhi_nonneg (S : AdditiveBSpec) (y : ℝ)
    (hy : 0 ≤ y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    0 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^
      (S.left.count + S.right.count) - 1 := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hdiv_nonneg : 0 ≤ residualCauchyConstant S * y / S.profileRadius :=
    div_nonneg (mul_nonneg hc.le hy) hρ.le
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by linarith
  have hsub_le_one : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by linarith
  have hinv : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    one_le_inv₀ hsub_pos |>.mpr hsub_le_one
  have hpow : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^
      (S.left.count + S.right.count) := one_le_pow₀ hinv
  linarith

private lemma pow_le_self_of_le_one {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) : e ^ k ≤ e := by
  have hpow : ∀ j : ℕ, e ^ j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ]
        calc e ^ j * e ≤ 1 * 1 := mul_le_mul ih he1 he0 (by norm_num)
          _ = 1 := one_mul 1
  cases k with
  | zero => omega
  | succ k =>
      have hk' : 1 ≤ Nat.succ k := hk
      rw [pow_succ]
      calc e ^ k * e ≤ 1 * e := mul_le_mul_of_nonneg_right (hpow k) he0
        _ = e := one_mul e

private lemma additiveFastDegree_eq_parts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    additiveFastDegree μ = (∑ i, residualLeftPart μ i) + ∑ j, residualRightPart μ j := by
  dsimp [additiveFastDegree]
  rw [Fin.sum_univ_add]
  simp [residualLeftPart, residualRightPart]

open Classical in
private lemma eval_realFastPolynomial_eq_restricted {n N : ℕ}
    (c : (Fin n → ℕ) → ℝ) (w : Fin n → ℝ) (P : (Fin n → ℕ) → Prop)
    (g : (Fin n → ℕ) → ℝ) (U : Finset (Fin n → ℕ))
    (hU : U = (((Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun a : Fin n → Fin (N + 1) => (∑ i : Fin n, (a i).val) ≤ N)).filter
          (fun a : Fin n → Fin (N + 1) => P (fun i : Fin n => (a i).val))).image
            (fun a : Fin n → Fin (N + 1) => fun i : Fin n => (a i).val))
    (hzero : ∀ μ, ¬ P μ → c μ = 0) (hmatch : ∀ μ, P μ → c μ = g μ) :
    MvPolynomial.eval w (realFastPolynomial N c) = ∑ μ ∈ U, g μ * ∏ i, w i ^ μ i := by
  rw [hU]
  let I : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun a => (∑ i, (a i).val) ≤ N)
  let I' : Finset (Fin n → Fin (N + 1)) := I.filter (fun a => P (fun i => (a i).val))
  let decode : (Fin n → Fin (N + 1)) → (Fin n → ℕ) := fun a i => (a i).val
  have hdrop :
      (∑ a ∈ I, c (decode a) * ∏ i, w i ^ (a i).val) =
        ∑ a ∈ I', c (decode a) * ∏ i, w i ^ (a i).val := by
    symm
    refine Finset.sum_subset (s₁ := I') (s₂ := I) ?_ ?_
    · intro a ha
      exact (Finset.mem_filter.mp ha).1
    intro a ha hnot
    have hP : ¬ P (decode a) := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
    rw [hzero (decode a) hP, zero_mul]
  have hdecode_inj : ∀ a ∈ I', ∀ b ∈ I', decode a = decode b → a = b := by
    intro a ha b hb h
    funext i
    apply Fin.ext
    exact congrFun h i
  calc
    MvPolynomial.eval w (realFastPolynomial N c) =
        ∑ a ∈ I, c (decode a) * ∏ i, w i ^ (a i).val := by
          simpa [I, decode] using
            (eval_realFastPolynomial_eq N c w)
    _ = ∑ a ∈ I', c (decode a) * ∏ i, w i ^ (a i).val := hdrop
    _ = ∑ a ∈ I', g (decode a) * ∏ i, w i ^ decode a i := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hmatch (decode a) ((Finset.mem_filter.mp ha).2)]
    _ = ∑ μ ∈ I'.image decode, g μ * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image]
          intro a ha b hb hEq
          exact hdecode_inj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hEq


set_option maxHeartbeats 0 in
/-- For each fixed right index the left sums of the recursive majorant converge on one fast
radius `y`, which depends only on the field's constants and on a uniform kernel bound `C₀` of
the pure column; the pure-column sum is small. Source: `06-additive.tex:357–415`. -/
theorem residual_column_sums (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualRightPart μ = 0 → J μ ≤ C₀)
    (hJcol : ∀ (n : Fin S.right.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualRightPart μ ≤ n → N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε)
    (hccol : ∀ n : Fin S.right.count → ℕ, ∃ C : ℝ, ∀ μ, residualRightPart μ ≤ n → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    (∀ n : Fin S.right.count → ℕ,
      Summable (fun m : Fin S.left.count → ℕ =>
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) ∧
      Summable (fun m : Fin S.left.count → ℕ =>
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).2)) ∧
    (∑' m : Fin S.left.count → ℕ,
        y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
  have hnonneg : ∀ m : Fin S.left.count → ℕ,
      0 ≤ y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 :=
    residual_col_term_nonneg S J cauchy hJ hc y hy.le 0
  have hpure_bound : ∀ u : Finset (Fin S.left.count → ℕ),
      ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) :=
    pure_col_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall
  have hpure_summable : Summable (fun m : Fin S.left.count → ℕ =>
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1) :=
    summable_fst_col_of_bound S J cauchy hJ hc y hy.le 0 _ hpure_bound
  have hpure_tsum : (∑' m : Fin S.left.count → ℕ,
      y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m 0)).1) ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) :=
    Real.tsum_le_of_sum_le hnonneg hpure_bound
  refine ⟨fun n => ⟨?_, summable_snd_col S J cauchy y n⟩, hpure_tsum⟩
  by_cases hn : n = 0
  · subst hn
    exact hpure_summable
  · by_cases h_empty : IsEmpty (Fin S.right.count)
    · have heq : n = 0 := funext fun x => (IsEmpty.false x).elim
      exact (hn heq).elim
    · by_cases h_left_empty : IsEmpty (Fin S.left.count)
      · have : Subsingleton (Fin S.left.count → ℕ) := inferInstance
        have : Finite (Fin S.left.count → ℕ) := Finite.of_subsingleton
        exact summable_of_hasFiniteSupport (Set.finite_univ.subset (Set.subset_univ _))
      · have h_bdd : ∃ C : ℝ, ∀ u : Finset (Fin S.left.count → ℕ),
            ∑ m ∈ u, y ^ (∑ i, m i) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 ≤ C := by
          classical
          let c := residualCauchyConstant S
          let X := S.stateRadius / (2 * c)
          let φ := (1 - c * y / S.profileRadius)⁻¹ ^
            (S.left.count + S.right.count) - 1
          let Y := 2 * S.field.bound * φ
          let δ := S.stateRadius / (16 * c)
          have hcpos : 0 < c := cauchy_constant_pos S
          have hφ : 0 ≤ φ := by
            exact residualColumnPhi_nonneg S y hy.le hyc
          have hXnonneg : 0 ≤ X := by
            dsimp [X]
            exact div_nonneg S.stateRadius_positive.le (by positivity)
          have hYnonneg : 0 ≤ Y := by
            dsimp [Y]
            exact mul_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) hφ
          have hδpos : 0 < δ := by
            dsimp [δ]
            exact div_pos S.stateRadius_positive (by positivity)
          rcases hccol n with ⟨C, hC⟩
          have hCnonneg : 0 ≤ C := by
            let μ₀ : AdditiveFastIndex S := Fin.append 0 n
            have hblock : residualRightPart μ₀ ≤ n := by
              rw [residualRightPart_append]
            exact (hc μ₀).trans (hC μ₀ hblock)
          let Q := Y * (1 + C * X)
          have hQnonneg : 0 ≤ Q := by
            dsimp [Q]
            positivity
          let ε := δ / (Q + 1)
          have hQden : 0 < Q + 1 := by linarith
          have hεpos : 0 < ε := by dsimp [ε]; positivity
          have hεsmall : ε * Q ≤ δ := by
            calc
              ε * Q = δ * (Q / (Q + 1)) := by
                dsimp [ε]
                ring
              _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
                ((div_le_iff₀ hQden).2 (by nlinarith [hQnonneg])) hδpos.le
              _ = δ := by ring
          let N := Classical.choose (hJcol n ε hεpos)
          have hN : ∀ μ, residualRightPart μ ≤ n → N ≤ ∑ i, residualLeftPart μ i → J μ ≤ ε :=
            Classical.choose_spec (hJcol n ε hεpos)
          let K := N + ∑ j, n j
          let B₀ : Finset (AdditiveFastIndex S) :=
            (Fintype.piFinset (fun _ : Fin (S.left.count + S.right.count) => Finset.Iic K)).filter
              (fun μ => residualRightPart μ ≤ n ∧
                (∑ i, residualLeftPart μ i) < N ∧ residualRightPart μ ≠ 0)
          let A₀ := ∑ μ ∈ B₀,
            y ^ (∑ i, residualLeftPart μ i) * (residualRecursiveBound S J cauchy μ).1
          have hA₀nonneg : 0 ≤ A₀ := by
            dsimp [A₀]
            apply Finset.sum_nonneg
            intro μ hμ
            exact mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
          have hA₀den : 0 < A₀ + 1 := by linarith
          have hρsmallpos : 0 < S.profileRadius / (2 * c) := by
            exact div_pos S.profileRadius_positive (by positivity [hcpos])
          let e := min y (min 1 (min (S.profileRadius / (2 * c)) (δ / (A₀ + 1))))
          have hepos : 0 < e := by
            dsimp [e]
            exact lt_min hy (lt_min zero_lt_one (lt_min hρsmallpos (div_pos hδpos hA₀den)))
          have he0 : 0 ≤ e := hepos.le
          have hey : e ≤ y := by dsimp [e]; exact min_le_left _ _
          have heone : e ≤ 1 := by
            dsimp [e]
            exact (min_le_right _ _).trans (min_le_left _ _)
          have herho : e ≤ S.profileRadius / (2 * c) := by
            dsimp [e]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have hefrac : e ≤ δ / (A₀ + 1) := by
            dsimp [e]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have heA₀ : e * A₀ ≤ δ := by
            calc
              e * A₀ ≤ (δ / (A₀ + 1)) * A₀ := mul_le_mul_of_nonneg_right hefrac hA₀nonneg
              _ = δ * A₀ / (A₀ + 1) := by ring
              _ ≤ δ := (div_le_iff₀ hA₀den).2 (by nlinarith [mul_nonneg hδpos.le hA₀nonneg])
          have heyce : 2 * c * e ≤ S.profileRadius := by
            have h := hyc
            dsimp [c] at *
            have hc' : 0 < residualCauchyConstant S := cauchy_constant_pos S
            have he' : e ≤ y := hey
            nlinarith [herho]
          let w : Fin (S.left.count + S.right.count) → ℝ := residualColumnWeights S y e
          let wt (μ : AdditiveFastIndex S) : ℝ := ∏ i, w i ^ μ i
          have hw_nonneg : ∀ i, 0 ≤ w i := by
            intro i
            refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
            · simp [w, residualColumnWeights]
              exact hy.le
            · simp [w, residualColumnWeights]
              exact he0
          have hwc : ∀ i, 2 * c * w i ≤ S.profileRadius := by
            intro i
            exact residualColumnWeights_cauchy_le S y e hyc he0 hey i
          have hXc : 2 * c * X ≤ S.stateRadius := by
            calc
              2 * c * X = S.stateRadius := by
                dsimp [X]
                exact mul_div_cancel₀ S.stateRadius (by positivity)
              _ ≤ S.stateRadius := le_rfl
          have hφprod :
              (∏ i : Fin (S.left.count + S.right.count),
                (1 - c * w i / S.profileRadius)⁻¹) - 1 ≤ φ := by
            have hdenY : 0 < 1 - c * y / S.profileRadius := by
              have hdiv : c * y / S.profileRadius ≤ 1 / 2 := by
                rw [div_le_iff₀ S.profileRadius_positive]
                linarith [hyc]
              linarith
            have hinvY : 0 ≤ (1 - c * y / S.profileRadius)⁻¹ := (inv_pos.mpr hdenY).le
            have hinvYeq : (∏ i : Fin (S.left.count + S.right.count),
                (1 - c * y / S.profileRadius)⁻¹) =
                  (1 - c * y / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hinvle (i : Fin (S.left.count + S.right.count)) :
                (1 - c * w i / S.profileRadius)⁻¹ ≤ (1 - c * y / S.profileRadius)⁻¹ := by
              have hwi : w i ≤ y := by
                refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
                · simp [w, residualColumnWeights]
                · simp [w, residualColumnWeights]
                  exact hey
              have hdeni : 0 < 1 - c * w i / S.profileRadius := by
                have hdiv : c * w i / S.profileRadius ≤ 1 / 2 := by
                  rw [div_le_iff₀ S.profileRadius_positive]
                  have hc' : 0 ≤ c := hcpos.le
                  nlinarith [hw_nonneg i, hwi, hwc i]
                linarith
              have hdenle : 1 - c * y / S.profileRadius ≤ 1 - c * w i / S.profileRadius := by
                have hc' : 0 ≤ c := hcpos.le
                have hdivle : c * w i / S.profileRadius ≤ c * y / S.profileRadius := by
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hwi hcpos.le) S.profileRadius_positive.le
                linarith
              have hrecip := one_div_le_one_div_of_le hdenY hdenle
              simpa [one_div] using hrecip
            have hprodle := Finset.prod_le_prod₀
              (s := (Finset.univ : Finset (Fin (S.left.count + S.right.count))))
              (fun i _ => (inv_pos.mpr (by
                have hdiv : c * w i / S.profileRadius ≤ 1 / 2 := by
                  rw [div_le_iff₀ S.profileRadius_positive]
                  linarith [hwc i]
                linarith)).le)
              (fun i _ => hinvle i)
            rw [hinvYeq] at hprodle
            dsimp [φ]
            linarith
          have h_degree_bound : ∀ L : ℕ, ∀ u : Finset (AdditiveFastIndex S),
              (∀ μ ∈ u, residualRightPart μ ≤ n ∧ additiveFastDegree μ ≤ L) →
              (∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).1 ≤ X) ∧
              (∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).2 ≤ Y) := by
            intro L
            induction L with
            | zero =>
                intro u hu
                have hsum1 : ∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).1 = 0 := by
                  apply Finset.sum_eq_zero
                  intro μ hμ
                  have hdeg := (hu μ hμ).2
                  have happend : (0 : AdditiveFastIndex S) =
                      Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) := by
                    funext i
                    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
                    · simp [Fin.append_left]
                    · simp [Fin.append_right]
                  have hμzero : μ = 0 := by
                    funext i
                    have hi : μ i ≤ ∑ j, μ j :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    exact Nat.le_zero.mp (hi.trans hdeg)
                  have hbound : (residualRecursiveBound S J cauchy μ).1 = 0 := by
                    rw [hμzero, happend]
                    exact residualRecursiveBound_zero_fst S J cauchy
                  rw [hbound, mul_zero]
                have hsum2 : ∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).2 = 0 := by
                  apply Finset.sum_eq_zero
                  intro μ hμ
                  have hdeg := (hu μ hμ).2
                  have happend : (0 : AdditiveFastIndex S) =
                      Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) := by
                    funext i
                    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
                    · simp [Fin.append_left]
                    · simp [Fin.append_right]
                  have hμzero : μ = 0 := by
                    funext i
                    have hi : μ i ≤ ∑ j, μ j :=
                      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    exact Nat.le_zero.mp (hi.trans hdeg)
                  have hbound : (residualRecursiveBound S J cauchy μ).2 = 0 := by
                    rw [hμzero]
                    exact residualRecursiveBound_zero_snd S J cauchy
                  rw [hbound, mul_zero]
                exact ⟨by rw [hsum1]; exact hXnonneg,
                  by rw [hsum2]; exact hYnonneg⟩
            | succ L ih =>
                intro u hu
                let predL : AdditiveFastIndex S → Prop := fun μ =>
                  residualRightPart μ ≤ n ∧ additiveFastDegree μ ≤ L
                let β : AdditiveFastIndex S → ℝ := fun μ =>
                  if predL μ then (residualRecursiveBound S J cauchy μ).1 else 0
                let βc : AdditiveFastIndex S → ℝ := fun μ =>
                  if predL μ then (residualRecursiveBound S J cauchy μ).2 else 0
                have hβ_nonneg : ∀ μ, 0 ≤ β μ := by
                  intro μ
                  dsimp [β]
                  split_ifs with h
                  · exact (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
                  · exact le_rfl
                have hβc_nonneg : ∀ μ, 0 ≤ βc μ := by
                  intro μ
                  dsimp [βc]
                  split_ifs with h
                  · exact (residualRecursiveBound_nonneg S J cauchy hJ hc μ).2
                  · exact le_rfl
                let U : Finset (Fin (S.left.count + S.right.count) → ℕ) :=
                  (((Finset.univ : Finset
                    (Fin (S.left.count + S.right.count) → Fin ((L + 1) + 1))).filter
                      (fun a => (∑ i, (a i).val) ≤ L + 1)).filter
                    (fun a => predL (fun i => (a i).val))).image
                      (fun a i => (a i).val)
                have hU : ∀ μ ∈ U, predL μ := by
                  intro μ hμ
                  simp only [U, Finset.mem_image] at hμ
                  rcases hμ with ⟨a, ha, rfl⟩
                  exact (Finset.mem_filter.mp ha).2
                have h_evalβ : MvPolynomial.eval w (realFastPolynomial (L + 1) β) =
                    ∑ μ ∈ U, (residualRecursiveBound S J cauchy μ).1 * wt μ := by
                  exact (eval_realFastPolynomial_eq_restricted
                      (n := S.left.count + S.right.count) (N := L + 1) β w predL
                      (fun μ => (residualRecursiveBound S J cauchy μ).1)
                      U (by
                        ext μ
                        simp [U, Finset.mem_image, Finset.mem_filter])
                      (by intro μ hμ; simp [β, predL, hμ])
                      (by intro μ hμ; simp [β, predL, hμ]))
                have h_evalβc : MvPolynomial.eval w (realFastPolynomial (L + 1) βc) =
                    ∑ μ ∈ U, (residualRecursiveBound S J cauchy μ).2 * wt μ := by
                  exact (eval_realFastPolynomial_eq_restricted
                      (n := S.left.count + S.right.count) (N := L + 1) βc w predL
                      (fun μ => (residualRecursiveBound S J cauchy μ).2)
                      U (by
                        ext μ
                        simp [U, Finset.mem_image, Finset.mem_filter])
                      (by intro μ hμ; simp [βc, predL, hμ])
                      (by intro μ hμ; simp [βc, predL, hμ]))
                have hIH := ih U hU
                have hβ_eval : MvPolynomial.eval w (realFastPolynomial (L + 1) β) ≤ X := by
                  rw [h_evalβ]
                  calc
                    ∑ μ ∈ U, (residualRecursiveBound S J cauchy μ).1 * wt μ =
                        ∑ μ ∈ U, wt μ * (residualRecursiveBound S J cauchy μ).1 := by
                          apply Finset.sum_congr rfl
                          intro μ hμ
                          ring
                    _ ≤ X := hIH.1
                have hβc_eval : MvPolynomial.eval w (realFastPolynomial (L + 1) βc) ≤ Y := by
                  rw [h_evalβc]
                  calc
                    ∑ μ ∈ U, (residualRecursiveBound S J cauchy μ).2 * wt μ =
                        ∑ μ ∈ U, wt μ * (residualRecursiveBound S J cauchy μ).2 := by
                          apply Finset.sum_congr rfl
                          intro μ hμ
                          ring
                    _ ≤ Y := hIH.2
                let Pcomp : MvPolynomial (Fin (S.left.count + S.right.count)) ℝ :=
                  (MvPolynomial.eval₂Hom MvPolynomial.C
                    (fun i : Fin (S.left.count + S.right.count + 1) =>
                      if h : i.val < S.left.count + S.right.count then
                        MvPolynomial.X ⟨i.val, h⟩
                      else realFastPolynomial (L + 1) β))
                    (realFastPolynomial (L + 1) (residualFieldMajorant S))
                let Pdrift : MvPolynomial (Fin (S.left.count + S.right.count)) ℝ :=
                  realFastPolynomial (L + 1) β * realFastPolynomial (L + 1) βc
                have hPcomp_nonneg : ∀ a, 0 ≤ Pcomp.coeff a := by
                  intro a
                  exact compPoly_coeff_nonneg S (L + 1) β hβ_nonneg a
                have hPdrift_nonneg : ∀ a, 0 ≤ Pdrift.coeff a := by
                  intro a
                  apply coeff_mul_nonneg
                    (realFastPolynomial (L + 1) β) (realFastPolynomial (L + 1) βc)
                    (fun m => realFastPolynomial_coeff_nonneg (L + 1) β hβ_nonneg m)
                    (fun m => realFastPolynomial_coeff_nonneg (L + 1) βc hβc_nonneg m) a
                have hcomp_eval_le : MvPolynomial.eval w Pcomp ≤ Y := by
                  have hcomp := eval_residualComposition_le S (L + 1) β hβ_nonneg w
                    hw_nonneg hwc X hβ_eval hXc
                  calc
                    MvPolynomial.eval w Pcomp ≤
                        2 * S.field.bound *
                          ((∏ i, (1 - residualCauchyConstant S * w i / S.profileRadius)⁻¹) - 1) := by
                            simpa [Pcomp] using hcomp
                    _ ≤ 2 * S.field.bound * φ := by
                          apply mul_le_mul_of_nonneg_left hφprod
                          exact mul_nonneg (by norm_num) S.field.bound_positive.le
                    _ = Y := by rfl
                let prev : AdditiveFastIndex S → AdditiveFastIndex S → ℝ := fun μ ν =>
                  if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
                let prevc : AdditiveFastIndex S → AdditiveFastIndex S → ℝ := fun μ ν =>
                  if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
                let F : AdditiveFastIndex S → ℝ := fun μ => residualCompositionMajorant S (prev μ) μ
                let D : AdditiveFastIndex S → ℝ := fun μ => residualDriftMajorant S (prev μ) (prevc μ) μ
                have hprev_nonneg_all : ∀ μ ν, 0 ≤ prev μ ν := by
                  intro μ ν
                  dsimp [prev]
                  split_ifs with hlt
                  · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
                  · exact le_rfl
                have hprevc_nonneg_all : ∀ μ ν, 0 ≤ prevc μ ν := by
                  intro μ ν
                  dsimp [prevc]
                  split_ifs with hlt
                  · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
                  · exact le_rfl
                let predOut : AdditiveFastIndex S → Prop := fun μ =>
                  residualRightPart μ ≤ n ∧ additiveFastDegree μ ≤ L + 1
                have hFcoeff : ∀ μ, predOut μ →
                    F μ ≤ Pcomp.coeff (Finsupp.equivFunOnFinite.symm μ) := by
                  intro μ hμ
                  have hprev_nonneg : ∀ ν, 0 ≤ prev μ ν := by
                    intro ν
                    dsimp [prev]
                    split_ifs with hlt
                    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
                    · exact le_rfl
                  have hprevc_nonneg : ∀ ν, 0 ≤ prevc μ ν := by
                    intro ν
                    dsimp [prevc]
                    split_ifs with hlt
                    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
                    · exact le_rfl
                  have hprev_le : ∀ ν, prev μ ν ≤ β ν := by
                    intro ν
                    by_cases hlt : ν < μ
                    · have hright := (residualRightPart_le_of_lt hlt).trans hμ.1
                      have hdeglt := additiveFastDegree_lt_of_lt hlt
                      have hpred : predL ν := ⟨hright, by omega⟩
                      simp [prev, hlt, β, predL, hpred]
                    · simp [prev, hlt]
                      exact hβ_nonneg ν
                  have hprevc_le : ∀ ν, prevc μ ν ≤ βc ν := by
                    intro ν
                    by_cases hlt : ν < μ
                    · have hright := (residualRightPart_le_of_lt hlt).trans hμ.1
                      have hdeglt := additiveFastDegree_lt_of_lt hlt
                      have hpred : predL ν := ⟨hright, by omega⟩
                      simp [prevc, hlt, βc, predL, hpred]
                    · simp [prevc, hlt]
                      exact hβc_nonneg ν
                  have hmono := residual_majorants_mono S (prev μ) β (prevc μ) βc
                    hprev_nonneg hprev_le hprevc_nonneg hprevc_le μ (L + 1) hμ.2
                  simpa [F, Pcomp] using hmono.1
                have hDcoeff : ∀ μ, predOut μ →
                    D μ ≤ Pdrift.coeff (Finsupp.equivFunOnFinite.symm μ) := by
                  intro μ hμ
                  have hprev_nonneg : ∀ ν, 0 ≤ prev μ ν := by
                    intro ν
                    dsimp [prev]
                    split_ifs with hlt
                    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
                    · exact le_rfl
                  have hprevc_nonneg : ∀ ν, 0 ≤ prevc μ ν := by
                    intro ν
                    dsimp [prevc]
                    split_ifs with hlt
                    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
                    · exact le_rfl
                  have hprev_le : ∀ ν, prev μ ν ≤ β ν := by
                    intro ν
                    by_cases hlt : ν < μ
                    · have hright := (residualRightPart_le_of_lt hlt).trans hμ.1
                      have hdeglt := additiveFastDegree_lt_of_lt hlt
                      have hpred : predL ν := ⟨hright, by omega⟩
                      simp [prev, hlt, β, predL, hpred]
                    · simp [prev, hlt]
                      exact hβ_nonneg ν
                  have hprevc_le : ∀ ν, prevc μ ν ≤ βc ν := by
                    intro ν
                    by_cases hlt : ν < μ
                    · have hright := (residualRightPart_le_of_lt hlt).trans hμ.1
                      have hdeglt := additiveFastDegree_lt_of_lt hlt
                      have hpred : predL ν := ⟨hright, by omega⟩
                      simp [prevc, hlt, βc, predL, hpred]
                    · simp [prevc, hlt]
                      exact hβc_nonneg ν
                  have hmono := residual_majorants_mono S (prev μ) β (prevc μ) βc
                    hprev_nonneg hprev_le hprevc_nonneg hprevc_le μ (L + 1) hμ.2
                  simpa [D, Pdrift] using hmono.2
                have hFnonneg (μ : AdditiveFastIndex S) (hμ : predOut μ) : 0 ≤ F μ :=
                  residualCompositionMajorant_nonneg S (prev μ) (hprev_nonneg_all μ) μ
                have hDnonneg (μ : AdditiveFastIndex S) (hμ : predOut μ) : 0 ≤ D μ :=
                  by
                    dsimp [D, residualDriftMajorant]
                    apply coeff_mul_nonneg
                      (realFastPolynomial (additiveFastDegree μ) (prev μ))
                      (realFastPolynomial (additiveFastDegree μ) (prevc μ))
                      (fun a => realFastPolynomial_coeff_nonneg _ (prev μ)
                        (hprev_nonneg_all μ) a)
                      (fun a => realFastPolynomial_coeff_nonneg _ (prevc μ)
                        (hprevc_nonneg_all μ) a)
                have hwt_nonneg (μ : AdditiveFastIndex S) : 0 ≤ wt μ := by
                  dsimp [wt]
                  apply Finset.prod_nonneg
                  intro i hi
                  exact pow_nonneg (hw_nonneg i) _
                have hcomp_sum : ∀ v : Finset (AdditiveFastIndex S),
                    (∀ μ ∈ v, predOut μ) →
                    ∑ μ ∈ v, wt μ * F μ ≤ Y := by
                  intro v hv
                  let s : Finset (Fin (S.left.count + S.right.count) →₀ ℕ) :=
                    v.image (fun μ => Finsupp.equivFunOnFinite.symm μ)
                  have hinj : ∀ μ₁ ∈ v, ∀ μ₂ ∈ v,
                      Finsupp.equivFunOnFinite.symm μ₁ = Finsupp.equivFunOnFinite.symm μ₂ → μ₁ = μ₂ := by
                    intro μ₁ hμ₁ μ₂ hμ₂ heq
                    exact Finsupp.equivFunOnFinite.symm.injective heq
                  have hsum_img :
                      ∑ a ∈ s, Pcomp.coeff a * ∏ i, w i ^ a i =
                        ∑ μ ∈ v, Pcomp.coeff (Finsupp.equivFunOnFinite.symm μ) * wt μ := by
                    rw [Finset.sum_image]
                    · refine Finset.sum_congr rfl (fun μ hμ => ?_)
                      simp [s, wt, Finsupp.equivFunOnFinite]
                    · exact hinj
                  calc
                    ∑ μ ∈ v, wt μ * F μ ≤
                        ∑ μ ∈ v, Pcomp.coeff (Finsupp.equivFunOnFinite.symm μ) * wt μ := by
                          apply Finset.sum_le_sum
                          intro μ hμ
                          calc
                            wt μ * F μ = F μ * wt μ := by ring
                            _ ≤ _ := mul_le_mul_of_nonneg_right (hFcoeff μ (hv μ hμ)) (hwt_nonneg μ)
                    _ = ∑ a ∈ s, Pcomp.coeff a * ∏ i, w i ^ a i := hsum_img.symm
                    _ ≤ MvPolynomial.eval w Pcomp := sum_coeff_mul_le_eval Pcomp hPcomp_nonneg w hw_nonneg s
                    _ ≤ Y := hcomp_eval_le
                have hdrift_sum : ∀ v : Finset (AdditiveFastIndex S),
                    (∀ μ ∈ v, predOut μ) →
                    ∑ μ ∈ v, wt μ * D μ ≤ X * Y := by
                  intro v hv
                  let s : Finset (Fin (S.left.count + S.right.count) →₀ ℕ) :=
                    v.image (fun μ => Finsupp.equivFunOnFinite.symm μ)
                  have hinj : ∀ μ₁ ∈ v, ∀ μ₂ ∈ v,
                      Finsupp.equivFunOnFinite.symm μ₁ = Finsupp.equivFunOnFinite.symm μ₂ → μ₁ = μ₂ := by
                    intro μ₁ hμ₁ μ₂ hμ₂ heq
                    exact Finsupp.equivFunOnFinite.symm.injective heq
                  have hsum_img :
                      ∑ a ∈ s, Pdrift.coeff a * ∏ i, w i ^ a i =
                        ∑ μ ∈ v, Pdrift.coeff (Finsupp.equivFunOnFinite.symm μ) * wt μ := by
                    rw [Finset.sum_image]
                    · refine Finset.sum_congr rfl (fun μ hμ => ?_)
                      simp [s, wt, Finsupp.equivFunOnFinite]
                    · exact hinj
                  have heval_prod : MvPolynomial.eval w Pdrift =
                      MvPolynomial.eval w (realFastPolynomial (L + 1) β) *
                        MvPolynomial.eval w (realFastPolynomial (L + 1) βc) := by
                    simp [Pdrift, map_mul]
                  have hEvalβnonneg : 0 ≤ MvPolynomial.eval w (realFastPolynomial (L + 1) β) := by
                    rw [eval_realFastPolynomial_eq]
                    apply Finset.sum_nonneg
                    intro a ha
                    exact mul_nonneg (hβ_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _)
                  have hEvalβcnonneg : 0 ≤ MvPolynomial.eval w (realFastPolynomial (L + 1) βc) := by
                    rw [eval_realFastPolynomial_eq]
                    apply Finset.sum_nonneg
                    intro a ha
                    exact mul_nonneg (hβc_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _)
                  calc
                    ∑ μ ∈ v, wt μ * D μ ≤
                        ∑ μ ∈ v, Pdrift.coeff (Finsupp.equivFunOnFinite.symm μ) * wt μ := by
                          apply Finset.sum_le_sum
                          intro μ hμ
                          calc
                            wt μ * D μ = D μ * wt μ := by ring
                            _ ≤ _ := mul_le_mul_of_nonneg_right (hDcoeff μ (hv μ hμ)) (hwt_nonneg μ)
                    _ = ∑ a ∈ s, Pdrift.coeff a * ∏ i, w i ^ a i := hsum_img.symm
                    _ ≤ MvPolynomial.eval w Pdrift := sum_coeff_mul_le_eval Pdrift hPdrift_nonneg w hw_nonneg s
                    _ = MvPolynomial.eval w (realFastPolynomial (L + 1) β) *
                        MvPolynomial.eval w (realFastPolynomial (L + 1) βc) := heval_prod
                    _ ≤ X * Y := by
                      calc
                        MvPolynomial.eval w (realFastPolynomial (L + 1) β) *
                            MvPolynomial.eval w (realFastPolynomial (L + 1) βc) ≤
                          X * MvPolynomial.eval w (realFastPolynomial (L + 1) βc) :=
                            mul_le_mul_of_nonneg_right hβ_eval hEvalβcnonneg
                        _ ≤ X * Y := mul_le_mul_of_nonneg_left hβc_eval hXnonneg
                have hfst_le (μ : AdditiveFastIndex S) (hμ : predOut μ) :
                    (residualRecursiveBound S J cauchy μ).1 ≤ J μ * (F μ + cauchy μ * D μ) := by
                  have heq := congrArg Prod.fst (residualRecursiveBound_eq S J cauchy μ)
                  rw [heq]
                  by_cases hi : additiveImbalance S μ ≠ 0
                  · simp only [if_pos hi]
                    dsimp [F, D]
                    rfl
                  · simp only [if_neg hi]
                    have hF := hFnonneg μ hμ
                    have hD := hDnonneg μ hμ
                    exact mul_nonneg (hJ μ) (add_nonneg hF (mul_nonneg (hc μ) hD))
                have hsnd_le (μ : AdditiveFastIndex S) (hμ : predOut μ) :
                    (residualRecursiveBound S J cauchy μ).2 ≤ F μ := by
                  have heq := congrArg Prod.snd (residualRecursiveBound_eq S J cauchy μ)
                  rw [heq]
                  by_cases hbal : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
                  · simpa [hbal, F, prev]
                  · simpa [hbal] using hFnonneg μ hμ
                have hsecond_sum :
                    ∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).2 ≤ Y := by
                  calc
                    ∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).2 ≤
                        ∑ μ ∈ u, wt μ * F μ := by
                          apply Finset.sum_le_sum
                          intro μ hμ
                          exact mul_le_mul_of_nonneg_left (hsnd_le μ (hu μ hμ)) (hwt_nonneg μ)
                    _ ≤ Y := hcomp_sum u hu
                let uPure : Finset (AdditiveFastIndex S) := u.filter (fun μ => residualRightPart μ = 0)
                let uInit : Finset (AdditiveFastIndex S) := u.filter
                  (fun μ => residualRightPart μ ≠ 0 ∧ (∑ i, residualLeftPart μ i) < N)
                let uTail : Finset (AdditiveFastIndex S) := u.filter
                  (fun μ => residualRightPart μ ≠ 0 ∧ N ≤ ∑ i, residualLeftPart μ i)
                let f : AdditiveFastIndex S → ℝ := fun μ =>
                  wt μ * (residualRecursiveBound S J cauchy μ).1
                have hdecomp : ∑ μ ∈ u, f μ =
                    (∑ μ ∈ uPure, f μ) + (∑ μ ∈ uInit, f μ) + ∑ μ ∈ uTail, f μ := by
                  rw [← Finset.sum_filter_add_sum_filter_not u
                    (fun μ => residualRightPart μ = 0) f]
                  rw [← Finset.sum_filter_add_sum_filter_not
                    (u.filter (fun μ => ¬ residualRightPart μ = 0))
                    (fun μ => (∑ i, residualLeftPart μ i) < N) f]
                  have hInitEq :
                      (u.filter (fun μ => ¬ residualRightPart μ = 0)).filter
                          (fun μ => (∑ i, residualLeftPart μ i) < N) = uInit := by
                    ext μ
                    simp [uInit, Finset.mem_filter, Finset.filter_filter]
                  have hTailEq :
                      (u.filter (fun μ => ¬ residualRightPart μ = 0)).filter
                          (fun μ => ¬ (∑ i, residualLeftPart μ i) < N) = uTail := by
                    ext μ
                    simp [uTail, Finset.mem_filter, Finset.filter_filter, not_lt]
                  rw [hInitEq, hTailEq]
                  simp [uPure]
                  ring
                let uM : Finset (Fin S.left.count → ℕ) := uPure.image residualLeftPart
                let g : (Fin S.left.count → ℕ) → ℝ := fun m =>
                  y ^ (∑ i, m i) *
                    (residualRecursiveBound S J cauchy (Fin.append m 0)).1
                have hPureInj : ∀ μ₁ ∈ uPure, ∀ μ₂ ∈ uPure,
                    residualLeftPart μ₁ = residualLeftPart μ₂ → μ₁ = μ₂ := by
                  intro μ₁ hμ₁ μ₂ hμ₂ hleft
                  have hr₁ : residualRightPart μ₁ = 0 := (Finset.mem_filter.mp hμ₁).2
                  have hr₂ : residualRightPart μ₂ = 0 := (Finset.mem_filter.mp hμ₂).2
                  have happend₁ : μ₁ = Fin.append (residualLeftPart μ₁) 0 :=
                    fin_append_zero_eq μ₁ (fun j => congrFun hr₁ j)
                  have happend₂ : μ₂ = Fin.append (residualLeftPart μ₂) 0 :=
                    fin_append_zero_eq μ₂ (fun j => congrFun hr₂ j)
                  rw [happend₁, happend₂, hleft]
                have hPureTerm (μ : AdditiveFastIndex S) (hμ : μ ∈ uPure) :
                    f μ = g (residualLeftPart μ) := by
                  have hr : residualRightPart μ = 0 := (Finset.mem_filter.mp hμ).2
                  let m := residualLeftPart μ
                  have happend : μ = Fin.append m 0 :=
                    fin_append_zero_eq μ (fun j => congrFun hr j)
                  have hwt : wt (Fin.append m 0) = y ^ (∑ i, m i) := by
                    dsimp [wt, w]
                    rw [residualColumnWeights_prod, residualLeftPart_append,
                      residualRightPart_append]
                    simp
                  calc
                    f μ = wt μ * (residualRecursiveBound S J cauchy μ).1 := rfl
                    _ = wt (Fin.append m 0) *
                        (residualRecursiveBound S J cauchy (Fin.append m 0)).1 := by rw [happend]
                    _ = g m := by rw [hwt]
                have hPureSum : ∑ μ ∈ uPure, f μ ≤
                    2 * C₀ * S.field.bound *
                      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) := by
                  have hsum_img : ∑ μ ∈ uPure, f μ = ∑ m ∈ uM, g m := by
                    rw [Finset.sum_congr rfl hPureTerm]
                    simpa [uM] using (Finset.sum_image hPureInj).symm
                  rw [hsum_img]
                  exact pure_col_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall uM
                let Z₀ := 2 * C₀ * S.field.bound *
                  ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1)
                have hsmallc :
                    8 * C₀ * S.field.bound *
                      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
                      residualCauchyConstant S ≤ S.stateRadius := by
                  calc
                    8 * C₀ * S.field.bound *
                        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
                        residualCauchyConstant S ≤
                      (S.stateRadius / residualCauchyConstant S) * residualCauchyConstant S :=
                        mul_le_mul_of_nonneg_right hsmall (cauchy_constant_pos S).le
                    _ = S.stateRadius := div_mul_cancel₀ _ (cauchy_constant_pos S).ne'
                have hZ₀le : Z₀ ≤ S.stateRadius / (4 * c) := by
                  apply (le_div_iff₀ (by positivity [hcpos])).2
                  dsimp [Z₀]
                  calc
                    2 * C₀ * S.field.bound *
                        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
                        (4 * c) =
                      8 * C₀ * S.field.bound *
                        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.left.count - 1) *
                        residualCauchyConstant S := by dsimp [c]; ring
                    _ ≤ S.stateRadius := hsmallc
                have hbudget : S.stateRadius / (4 * c) + δ + δ ≤ X := by
                  dsimp [δ, X]
                  have hcne : c ≠ 0 := ne_of_gt hcpos
                  field_simp [hcne]
                  nlinarith [S.stateRadius_positive.le]
                have hPureBudget : ∑ μ ∈ uPure, f μ ≤ S.stateRadius / (4 * c) :=
                  hPureSum.trans hZ₀le
                have hInitB₀ : ∀ μ ∈ uInit, μ ∈ B₀ := by
                  intro μ hμ
                  have hμ' := Finset.mem_filter.mp hμ
                  have hblock : residualRightPart μ ≤ n := (hu μ hμ'.1).1
                  have hleftlt : (∑ i, residualLeftPart μ i) < N := hμ'.2.2
                  have hrightne : residualRightPart μ ≠ 0 := hμ'.2.1
                  have hcoord : ∀ k : Fin (S.left.count + S.right.count), μ k ≤ K := by
                    intro k
                    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
                    · have hsingle : residualLeftPart μ i ≤ ∑ i', residualLeftPart μ i' :=
                        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      have hcoord' : μ (Fin.castAdd S.right.count i) ≤ ∑ i', residualLeftPart μ i' := by
                        simpa [residualLeftPart] using hsingle
                      dsimp [K]
                      omega
                    · have hsingle : residualRightPart μ j ≤ ∑ j', n j' :=
                        calc
                          residualRightPart μ j ≤ n j := hblock j
                          _ ≤ ∑ j', n j' :=
                            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                      have hcoord' : μ (Fin.natAdd S.left.count j) ≤ ∑ j', n j' := by
                        simpa [residualRightPart] using hsingle
                      dsimp [K]
                      omega
                  apply Finset.mem_filter.mpr
                  refine ⟨?_, ⟨hblock, hleftlt, hrightne⟩⟩
                  rw [Fintype.mem_piFinset]
                  intro k
                  rw [Finset.mem_Iic]
                  exact hcoord k
                have hInitAll : ∑ μ ∈ B₀, wt μ * (residualRecursiveBound S J cauchy μ).1 ≤ e * A₀ := by
                  calc
                    ∑ μ ∈ B₀, wt μ * (residualRecursiveBound S J cauchy μ).1 ≤
                        ∑ μ ∈ B₀, e *
                          (y ^ (∑ i, residualLeftPart μ i) *
                            (residualRecursiveBound S J cauchy μ).1) := by
                          apply Finset.sum_le_sum
                          intro μ hμ
                          have hr : residualRightPart μ ≠ 0 := (Finset.mem_filter.mp hμ).2.2.2
                          have hk : 1 ≤ ∑ j, residualRightPart μ j := by
                            by_contra hnot
                            have hzero : ∑ j, residualRightPart μ j = 0 := by omega
                            apply hr
                            ext j
                            have hsingle : residualRightPart μ j ≤ ∑ j', residualRightPart μ j' :=
                              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                            exact Nat.le_zero.mp (hzero ▸ hsingle)
                          have hpow := pow_le_self_of_le_one he0 heone _ hk
                          have hcoef : 0 ≤ y ^ (∑ i, residualLeftPart μ i) *
                              (residualRecursiveBound S J cauchy μ).1 :=
                            mul_nonneg (pow_nonneg hy.le _)
                              (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
                          dsimp [wt, w]
                          rw [residualColumnWeights_prod]
                          calc
                            (y ^ (∑ i, residualLeftPart μ i) *
                                e ^ (∑ j, residualRightPart μ j)) *
                                (residualRecursiveBound S J cauchy μ).1 =
                              e ^ (∑ j, residualRightPart μ j) *
                                (y ^ (∑ i, residualLeftPart μ i) *
                                  (residualRecursiveBound S J cauchy μ).1) := by ring
                            _ ≤ e * (y ^ (∑ i, residualLeftPart μ i) *
                                  (residualRecursiveBound S J cauchy μ).1) :=
                              mul_le_mul_of_nonneg_right hpow hcoef
                    _ = e * A₀ := by
                          rw [← Finset.mul_sum]
                have hInitSum : ∑ μ ∈ uInit, f μ ≤ δ := by
                  have hsubset : uInit ⊆ B₀ := hInitB₀
                  calc
                    ∑ μ ∈ uInit, f μ ≤ ∑ μ ∈ B₀,
                        wt μ * (residualRecursiveBound S J cauchy μ).1 :=
                          Finset.sum_le_sum_of_subset_of_nonneg hsubset
                            (fun μ _ _ => mul_nonneg (hwt_nonneg μ)
                              (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1)
                    _ ≤ e * A₀ := hInitAll
                    _ ≤ δ := heA₀
                have hTailOut : ∀ μ ∈ uTail, predOut μ := by
                  intro μ hμ
                  have hμ' := Finset.mem_filter.mp hμ
                  exact ⟨(hu μ hμ'.1).1, (hu μ hμ'.1).2⟩
                have hTailBlock : ∀ μ ∈ uTail, residualRightPart μ ≤ n :=
                  fun μ hμ => (hTailOut μ hμ).1
                have hTailTerm (μ : AdditiveFastIndex S) (hμ : μ ∈ uTail) :
                    f μ ≤ ε * (wt μ * F μ) + ε * C * (wt μ * D μ) := by
                  have hμ' := Finset.mem_filter.mp hμ
                  have hblock := (hu μ hμ'.1).1
                  have hF := hFnonneg μ (hTailOut μ hμ)
                  have hD := hDnonneg μ (hTailOut μ hμ)
                  have hJsmall := hN μ hblock hμ'.2.2
                  have hCbound := hC μ hblock
                  have hrecursive := hfst_le μ (hTailOut μ hμ)
                  have hbase : J μ * (F μ + cauchy μ * D μ) ≤ ε * (F μ + C * D μ) := by
                    calc
                      J μ * (F μ + cauchy μ * D μ) ≤ ε * (F μ + cauchy μ * D μ) :=
                        mul_le_mul_of_nonneg_right hJsmall
                          (add_nonneg hF (mul_nonneg (hc μ) hD))
                      _ ≤ ε * (F μ + C * D μ) :=
                        mul_le_mul_of_nonneg_left
                          (calc
                            F μ + cauchy μ * D μ = cauchy μ * D μ + F μ := by ring
                            _ ≤ C * D μ + F μ := add_le_add_left
                              (mul_le_mul_of_nonneg_right hCbound hD) (F μ)
                            _ = F μ + C * D μ := by ring) hεpos.le
                  calc
                    wt μ * (residualRecursiveBound S J cauchy μ).1 ≤
                        wt μ * (J μ * (F μ + cauchy μ * D μ)) :=
                          mul_le_mul_of_nonneg_left hrecursive (hwt_nonneg μ)
                    _ ≤ wt μ * (ε * (F μ + C * D μ)) :=
                          mul_le_mul_of_nonneg_left hbase (hwt_nonneg μ)
                    _ = ε * (wt μ * F μ) + ε * C * (wt μ * D μ) := by ring
                have hTailSum : ∑ μ ∈ uTail, f μ ≤ δ := by
                  calc
                    ∑ μ ∈ uTail, f μ ≤
                        ∑ μ ∈ uTail, (ε * (wt μ * F μ) + ε * C * (wt μ * D μ)) :=
                          by
                            apply Finset.sum_le_sum
                            intro μ hμ
                            exact hTailTerm μ hμ
                    _ = ε * (∑ μ ∈ uTail, wt μ * F μ) +
                        (ε * C) * (∑ μ ∈ uTail, wt μ * D μ) := by
                          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    _ ≤ ε * Y + (ε * C) * (X * Y) := by
                          apply add_le_add
                          · exact mul_le_mul_of_nonneg_left (hcomp_sum uTail hTailOut) hεpos.le
                          · exact mul_le_mul_of_nonneg_left (hdrift_sum uTail hTailOut)
                              (mul_nonneg hεpos.le hCnonneg)
                    _ = ε * Q := by dsimp [Q]; ring
                    _ ≤ δ := hεsmall
                refine ⟨?_, hsecond_sum⟩
                rw [hdecomp]
                change (∑ μ ∈ uPure, f μ) + (∑ μ ∈ uInit, f μ) + ∑ μ ∈ uTail, f μ ≤ X
                exact (add_le_add (add_le_add hPureBudget hInitSum) hTailSum).trans hbudget
          have hall : ∀ u : Finset (AdditiveFastIndex S),
              (∀ μ ∈ u, residualRightPart μ ≤ n) →
              (∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).1 ≤ X) ∧
              (∑ μ ∈ u, wt μ * (residualRecursiveBound S J cauchy μ).2 ≤ Y) := by
            intro u hu
            let L := ∑ μ ∈ u, additiveFastDegree μ
            have hdeg : ∀ μ ∈ u, additiveFastDegree μ ≤ L := by
              intro μ hμ
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ
            apply h_degree_bound L u
            intro μ hμ
            exact ⟨hu μ hμ, hdeg μ hμ⟩
          have h_bdd' : ∀ u : Finset (Fin S.left.count → ℕ),
              ∑ m ∈ u, y ^ (∑ i, m i) *
                (residualRecursiveBound S J cauchy (Fin.append m n)).1 ≤ X / e ^ (∑ j, n j) := by
            intro u
            let v : Finset (AdditiveFastIndex S) := u.image (fun m => Fin.append m n)
            have hinj : ∀ m₁ ∈ u, ∀ m₂ ∈ u, Fin.append m₁ n = Fin.append m₂ n → m₁ = m₂ := by
              intro m₁ hm₁ m₂ hm₂ h
              ext i
              have hi := congrFun h (Fin.castAdd S.right.count i)
              simpa using hi
            have hsum :
                ∑ μ ∈ v, wt μ * (residualRecursiveBound S J cauchy μ).1 =
                  e ^ (∑ j, n j) *
                    ∑ m ∈ u, y ^ (∑ i, m i) *
                      (residualRecursiveBound S J cauchy (Fin.append m n)).1 := by
              rw [Finset.sum_image]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun m hm => ?_)
                change (∏ i, residualColumnWeights S y e i ^ Fin.append m n i) *
                    (residualRecursiveBound S J cauchy (Fin.append m n)).1 = _
                rw [residualColumnWeights_prod]
                rw [residualLeftPart_append, residualRightPart_append]
                ring
              · exact hinj
            have hvblock : ∀ μ ∈ v, residualRightPart μ ≤ n := by
              intro μ hμ
              rcases Finset.mem_image.mp hμ with ⟨m, hm, rfl⟩
              rw [residualRightPart_append]
            have hsum_bound := (hall v hvblock).1
            have hepow_pos : 0 < e ^ (∑ j, n j) := pow_pos hepos _
            rw [hsum] at hsum_bound
            apply (le_div_iff₀ hepow_pos).2
            simpa [mul_comm] using hsum_bound
          refine ⟨X / e ^ (∑ j, n j), h_bdd'⟩
        rcases h_bdd with ⟨C, hC⟩
        exact summable_fst_col_of_bound S J cauchy hJ hc y hy.le n C hC

end Hilbert16.AdditiveB
