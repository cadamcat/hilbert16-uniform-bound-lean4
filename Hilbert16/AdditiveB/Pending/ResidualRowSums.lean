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
/-! # Fixed-left sums of the recursive majorant converge on one fast radius -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `b := residualRecursiveBound S J cauchy` (unfold with
`WellFounded.fix_eq`), `c := residualCauchyConstant S`, `r := S.stateRadius`, and for a weight
vector `w` (`w j := e` on left variables, `y` on right ones) and a finite set `I` of indices put
`Ψ I := Σ_{μ ∈ I} w^μ ((b μ).1)`, `Ψc I` the same with `.2`. Key inequality: for `I_L` the
indices of a down-closed set with total degree `≤ L`, every `F_μ` (`μ ∈ I_L`) is at most the
coefficient at `μ` of ONE substitution with cutoff `L` and transformation majorant `b.1`
restricted to `I_{L-1}` (`residual_majorants_mono`; `F_μ` reads only `ν < μ`, `|ν| < |μ|`), so
`Σ_{μ ∈ I_L} w^μ F_μ ≤ eval w (…) ≤ 2 bound (∏ⱼ (1 - c wⱼ/ρ)⁻¹ - 1)` whenever
`Ψ I_{L-1} ≤ r / (2c)` (`sum_coeff_mul_le_eval`, `eval_residualComposition_le`); likewise
`Σ w^μ D_μ ≤ Ψ I_{L-1} · Ψc I_{L-1}`.
(1) Pure row (`e = 0`, `I_L` = left part `0`, degree `≤ L`): the second components vanish
there (balanced needs positive left charge), so the drift majorants vanish, and
`(b μ).1 ≤ C₀ F_μ` (`hJpure`). Induction on `L`: `Ψ I_L ≤ 2 C₀ bound φ ≤ r/(4c)` with
`φ := (1 - c y/ρ)⁻¹ ^ H - 1` (`hsmall`). Hence summability (bounded partial sums of a
nonnegative family, `summable_of_sum_le`) and the bound on the `tsum`.
(2) Fixed `m`: block `B := {μ : left part ≤ m}` (down-closed, finitely many left parts). Let
`C₁ := sup cauchy` on `B` (`hcrow`) and `X₀ := r/(4c)` (bound of the pure row, from (1)). Choose
`ε > 0` with `ε · 2 bound φ₂ (1 + C₁ r/(2c)) ≤ r/(16c)`, where `φ₂ := (1 - c/ρ · max e y)⁻¹^{L+H} - 1`
is bounded for `e ≤ y`; get `N` from `hJrow m ε`. The initial set `B₀ := {μ ∈ B : |right part| < N}`
is finite; choose `0 < e ≤ y` so small that `Σ_{μ ∈ B₀, left part ≠ 0} w^μ ((b μ).1 + (b μ).2) ≤ r/(16c)`
(each term has a factor `e`). Induction on `L`: `Ψ (B ∩ deg ≤ L) ≤ X₀ + r/(16c) + ε·(…) ≤ r/(2c)`
(entries of `B₀` with left part `0` are pure-row entries; entries outside `B₀` have `J ≤ ε`). The
partial sums of row `m` are at most `e^{-|m|}` times this bound: summable; the second
components likewise (`Ψc ≤ 2 bound φ₂`). -/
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

private lemma residualLeftPart_eq_zero_of_lt {S : AdditiveBSpec} {μ ν : AdditiveFastIndex S}
    (hμ : residualLeftPart μ = 0) (hν : ν < μ) :
    residualLeftPart ν = 0 := by
  ext i
  have hle : ν (Fin.castAdd S.right.count i) ≤ μ (Fin.castAdd S.right.count i) := hν.le _
  have h0 : μ (Fin.castAdd S.right.count i) = 0 := congrFun hμ i
  rw [h0] at hle
  have : residualLeftPart ν i = 0 := by
    dsimp [residualLeftPart]
    omega
  exact this

open Classical in
private lemma residualRecursiveBound_eq (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualRecursiveBound S J cauchy μ =
      let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
      let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S β μ else 0) := by
  classical
  rw [residualRecursiveBound, WellFounded.fix_eq]
  dsimp only
  simp only [dite_eq_ite]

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

private lemma residualRecursiveBound_snd_of_left_zero (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualLeftPart μ = 0) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  classical
  rw [residualRecursiveBound_eq S J cauchy μ]
  dsimp
  have hcharge : additiveLeftCharge S μ = 0 := by
    dsimp [additiveLeftCharge]
    have hcoord (i : Fin S.left.count) : μ (Fin.castAdd S.right.count i) = 0 := by
      have := congrFun hμ i
      exact this
    simp [hcoord]
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    intro h
    rw [hcharge] at h
    exact lt_irrefl 0 h.2
  simp [hcond]

open Classical in
private lemma residualRecursiveBound_pure_row_fst_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (n : Fin S.right.count → ℕ) :
    (residualRecursiveBound S J cauchy (Fin.append (0 : Fin S.left.count → ℕ) n)).1 ≤
      C₀ * residualCompositionMajorant S
        (fun ν => if ν < Fin.append (0 : Fin S.left.count → ℕ) n then (residualRecursiveBound S J cauchy ν).1 else 0)
        (Fin.append (0 : Fin S.left.count → ℕ) n) := by
  classical
  let μ : AdditiveFastIndex S := Fin.append (0 : Fin S.left.count → ℕ) n
  have hμ_left : residualLeftPart μ = 0 := by
    ext i
    dsimp [residualLeftPart, μ]
    rw [Fin.append_left]
    rfl
  let β : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
  let βc : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
  have hβc_zero : βc = fun _ => 0 := by
    funext ν
    dsimp [βc]
    split_ifs with h
    · have hν_left := residualLeftPart_eq_zero_of_lt hμ_left h
      exact residualRecursiveBound_snd_of_left_zero S J cauchy ν hν_left
    · rfl
  have hdrift_zero : residualDriftMajorant S β βc μ = 0 := by
    rw [hβc_zero]
    exact residualDriftMajorant_zero S β μ
  have hcomp_nonneg : 0 ≤ residualCompositionMajorant S β μ := by
    refine residualCompositionMajorant_nonneg S β ?_ μ
    intro ν
    dsimp [β]
    split_ifs with h
    · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
    · exact le_rfl
  rw [residualRecursiveBound_eq S J cauchy μ]
  dsimp only
  split_ifs with himbal
  · rw [hdrift_zero, mul_zero, add_zero]
    have hJ_le := hJpure μ hμ_left
    exact mul_le_mul_of_nonneg_right hJ_le hcomp_nonneg
  · exact mul_nonneg hC₀ hcomp_nonneg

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

private lemma pure_weights_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (j : Fin (S.left.count + S.right.count)) :
    0 ≤ Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) j := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact le_rfl
  · rw [Fin.append_right]
    exact hy

private lemma pure_weights_cauchy_le (S : AdditiveBSpec) (y : ℝ)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (j : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) j ≤ S.profileRadius := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    dsimp
    rw [mul_zero]
    exact S.profileRadius_positive.le
  · rw [Fin.append_right]
    exact hyc

private lemma cauchy_constant_pos (S : AdditiveBSpec) :
    0 < residualCauchyConstant S := by
  dsimp [residualCauchyConstant]
  have : 0 < (S.left.count + S.right.count + 1 : ℝ) := by positivity
  positivity

private lemma pure_row_phi_nonneg (S : AdditiveBSpec) (y : ℝ) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    0 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1 := by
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
  have hpow_ge_one : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count :=
    one_le_pow₀ hinv_ge_one
  linarith

private lemma pure_row_hZc (S : AdditiveBSpec) (C₀ y : ℝ) (hC₀ : 0 ≤ C₀) (hy : 0 ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) ≤
      S.stateRadius := by
  have hc := cauchy_constant_pos S
  have hphi := pure_row_phi_nonneg S y hy hyc
  have hB := S.field.bound_positive.le
  have hsmall' : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
      residualCauchyConstant S ≤ S.stateRadius :=
    (le_div_iff₀ hc).mp hsmall
  have hterm_nonneg : 0 ≤ C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
      residualCauchyConstant S := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hC₀ hB) hphi) hc.le
  calc 2 * residualCauchyConstant S *
      (2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) =
      4 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
        residualCauchyConstant S) := by ring
    _ ≤ 8 * (C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
        residualCauchyConstant S) := by linarith
    _ = 8 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) *
        residualCauchyConstant S := by ring
    _ ≤ S.stateRadius := hsmall'

private lemma prod_one_sub_pure_weights (S : AdditiveBSpec) (y : ℝ) :
    ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) j) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ = 1 := by
    have : ∀ i : Fin S.left.count, (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) / S.profileRadius)⁻¹ = 1 := by
      intro i
      rw [Fin.append_left]
      dsimp
      rw [mul_zero, zero_div, sub_zero, inv_one]
    simp_rw [this, Finset.prod_const_one]
  have hright : ∏ j : Fin S.right.count,
      (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ =
    (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count := by
    have : ∀ j : Fin S.right.count,
        (1 - residualCauchyConstant S * (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) / S.profileRadius)⁻¹ =
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
      intro j
      rw [Fin.append_right]
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hleft, one_mul, hright]

private lemma pure_weights_prod_eq_zero (S : AdditiveBSpec) (y : ℝ) (μ : AdditiveFastIndex S)
    (hμ : residualLeftPart μ ≠ 0) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) i) ^ μ i = 0 := by
  rw [Fin.prod_univ_add]
  have : ∃ i : Fin S.left.count, μ (Fin.castAdd S.right.count i) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hμ
    ext i
    exact hzero i
  rcases this with ⟨i, hi⟩
  have hzero_i : (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) ^ μ (Fin.castAdd S.right.count i) = 0 := by
    rw [Fin.append_left]
    exact zero_pow hi
  have hleft : ∏ i' : Fin S.left.count,
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i')) ^ μ (Fin.castAdd S.right.count i') = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero_i
  rw [hleft, zero_mul]

private lemma pure_weights_prod_eq_pow_sum (S : AdditiveBSpec) (y : ℝ) (n : Fin S.right.count → ℕ) :
    ∏ i : Fin (S.left.count + S.right.count),
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) i) ^ (Fin.append (0 : Fin S.left.count → ℕ) n i) =
    y ^ (∑ j, n j) := by
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.castAdd S.right.count i)) ^
        (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.castAdd S.right.count i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fin.append_left, Fin.append_left]
    exact pow_zero 0
  have hright : ∏ j : Fin S.right.count,
      (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) ^
        (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.natAdd S.left.count j)) =
      y ^ (∑ j, n j) := by
    have : ∀ j : Fin S.right.count,
        (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y) (Fin.natAdd S.left.count j)) ^
          (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.natAdd S.left.count j)) = y ^ n j := by
      intro j
      rw [Fin.append_right, Fin.append_right]
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ n y
  rw [hleft, one_mul, hright]

private lemma summable_snd_row (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (y : ℝ) (m : Fin S.left.count → ℕ) :
    Summable (fun n : Fin S.right.count → ℕ =>
      y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).2) := by
  classical
  let K := ∑ i, S.left.weight i * m i
  let s : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  refine summable_of_hasFiniteSupport ?_
  refine Set.Finite.subset (Finset.finite_toSet s) ?_
  intro n hn
  by_contra hnot
  have hns : n ∉ s := fun hmem => hnot (Finset.mem_coe.mpr hmem)
  rw [Fintype.mem_piFinset] at hns
  push Not at hns
  rcases hns with ⟨j, hj⟩
  rw [Finset.mem_Iic] at hj
  have hj_gt : K < n j := by omega
  have hpos : 0 < S.right.weight j := S.right.positive j
  have hle : n j ≤ S.right.weight j * n j := by
    have h1 : 1 ≤ S.right.weight j := hpos
    calc n j = 1 * n j := by rw [one_mul]
      _ ≤ S.right.weight j * n j := Nat.mul_le_mul_right (n j) h1
  have hsum_le : S.right.weight j * n j ≤ ∑ j', S.right.weight j' * n j' :=
    Finset.single_le_sum (f := fun j' => S.right.weight j' * n j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hright_gt : K < ∑ j', S.right.weight j' * n j' :=
    hj_gt.trans_le (hle.trans hsum_le)
  have hright_charge : additiveRightCharge S (Fin.append m n) = ∑ j', S.right.weight j' * n j' := by
    dsimp [additiveRightCharge]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [Fin.append_right]
  have hleft_charge : additiveLeftCharge S (Fin.append m n) = K := by
    dsimp [additiveLeftCharge, K]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.append_left]
  have himbal : additiveImbalance S (Fin.append m n) ≠ 0 := by
    dsimp [additiveImbalance]
    rw [hright_charge, hleft_charge]
    intro heq
    omega
  have hbound_eq := WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S β μ else 0))
    (Fin.append m n)
  have hsnd_zero : (residualRecursiveBound S J cauchy (Fin.append m n)).2 = 0 := by
    dsimp [residualRecursiveBound]
    rw [hbound_eq]
    dsimp
    have hcond : ¬(additiveImbalance S (Fin.append m n) = 0 ∧ 0 < additiveLeftCharge S (Fin.append m n)) := by
      intro h
      exact himbal h.1
    simp [hcond]
  apply hn
  dsimp [Function.support]
  rw [hsnd_zero, mul_zero]

private lemma additiveFastDegree_pure (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    additiveFastDegree (Fin.append (0 : Fin S.left.count → ℕ) n) = ∑ j, n j := by
  dsimp [additiveFastDegree]
  rw [Fin.sum_univ_add]
  have hleft : ∑ i : Fin S.left.count, (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.castAdd S.right.count i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fin.append_left]
    rfl
  have hright : ∑ j : Fin S.right.count, (Fin.append (0 : Fin S.left.count → ℕ) n (Fin.natAdd S.left.count j)) = ∑ j, n j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.append_right]
  rw [hleft, zero_add, hright]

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

private lemma residualRightPart_append_zero (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) :
    residualRightPart (Fin.append (0 : Fin S.left.count → ℕ) n) = n := by
  ext j
  dsimp [residualRightPart]
  rw [Fin.append_right]

open Classical in
private lemma eval_realFastPolynomial_pure_le_Z (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (L : ℕ)
    (ih : ∀ L' < L, ∀ u : Finset (Fin S.right.count → ℕ), (∀ n ∈ u, ∑ j, n j ≤ L') →
      ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1))
    (β : AdditiveFastIndex S → ℝ)
    (hβ : β = fun ν => if residualLeftPart ν = 0 ∧ additiveFastDegree ν < L then
      (residualRecursiveBound S J cauchy ν).1 else 0) :
    MvPolynomial.eval (Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y)) (realFastPolynomial L β) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  let Z := 2 * C₀ * S.field.bound *
    ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)
  have hZ_nonneg : 0 ≤ Z := by
    refine mul_nonneg (mul_nonneg (by linarith) S.field.bound_positive.le) ?_
    exact pure_row_phi_nonneg S y hy.le hyc
  let w : Fin (S.left.count + S.right.count) → ℝ :=
    Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y)
  by_cases hL0 : L = 0
  · subst hL0
    have hβ0 : β = fun _ => 0 := by
      ext ν
      rw [hβ]
      dsimp
      have : ¬(additiveFastDegree ν < 0) := by omega
      simp [this]
    rw [hβ0, realFastPolynomial_zero, map_zero]
    exact hZ_nonneg
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    let L' := L - 1
    have hL' : L' < L := Nat.sub_lt hLpos (by omega)
    rw [eval_realFastPolynomial_eq]
    let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ L)
    have hterm : ∀ μ ∈ s, β (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
        if residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L' then
          y ^ (∑ j, (residualRightPart (fun i => (μ i).val)) j) *
            (residualRecursiveBound S J cauchy (Fin.append 0 (residualRightPart (fun i => (μ i).val)))).1
        else 0 := by
      intro μ _
      rw [hβ]
      dsimp
      have hdeg_iff : additiveFastDegree (fun i => (μ i).val) < L ↔ additiveFastDegree (fun i => (μ i).val) ≤ L' := by
        dsimp [L']
        omega
      have hcond_iff : (residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) < L) ↔
          (residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L') := by
        rw [hdeg_iff]
      by_cases hcond : residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L'
      · have hcond_old : residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) < L :=
          hcond_iff.mpr hcond
        rw [if_pos hcond_old, if_pos hcond]
        have hμ_eq : (fun i => (μ i).val) = Fin.append (0 : Fin S.left.count → ℕ) (residualRightPart (fun i => (μ i).val)) := by
          ext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i
          · rw [Fin.append_left]
            exact congrFun hcond.1 i
          · rw [Fin.append_right]
            rfl
        have hprod : ∏ i, w i ^ (μ i).val = y ^ (∑ j, (residualRightPart (fun i => (μ i).val)) j) := by
          conv => lhs; arg 2; ext i; rw [congrFun hμ_eq i]
          exact pure_weights_prod_eq_pow_sum S y (residualRightPart (fun i => (μ i).val))
        rw [hμ_eq, hprod, residualRightPart_append_zero, mul_comm]
      · have hcond_old : ¬(residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) < L) := by
          intro h
          exact hcond (hcond_iff.mp h)
        rw [if_neg hcond_old, if_neg hcond, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    let s_good := s.filter (fun μ => residualLeftPart (fun i => (μ i).val) = 0 ∧ additiveFastDegree (fun i => (μ i).val) ≤ L')
    let to_right : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → (Fin S.right.count → ℕ) :=
      fun μ => residualRightPart (fun i => (μ i).val)
    let u := s_good.image to_right
    have hginj : Set.InjOn to_right (↑s_good : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
      intro μ₁ h₁ μ₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      ext i
      induction i using Fin.addCases with
      | left i =>
        have h1i : (μ₁ (Fin.castAdd S.right.count i)).val = 0 := congrFun h₁.2.1 i
        have h2i : (μ₂ (Fin.castAdd S.right.count i)).val = 0 := congrFun h₂.2.1 i
        rw [h1i, h2i]
      | right j =>
        have heqj : (μ₁ (Fin.natAdd S.left.count j)).val = (μ₂ (Fin.natAdd S.left.count j)).val := congrFun heq j
        exact heqj
    have hsum_eq : (∑ μ ∈ s_good, y ^ (∑ j, to_right μ j) * (residualRecursiveBound S J cauchy (Fin.append 0 (to_right μ))).1) =
        ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 := by
      dsimp [u]
      exact (Finset.sum_image (f := fun n => y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) hginj).symm
    change (∑ μ ∈ s_good, y ^ (∑ j, to_right μ j) * (residualRecursiveBound S J cauchy (Fin.append 0 (to_right μ))).1) ≤ Z
    rw [hsum_eq]
    refine ih L' hL' u ?_
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨μ, hμ, rfl⟩
    rw [Finset.mem_filter] at hμ
    have hdeg := hμ.2.2
    have hleft := hμ.2.1
    have heq : (fun i => (μ i).val) = Fin.append (0 : Fin S.left.count → ℕ) (residualRightPart (fun i => (μ i).val)) := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        have := congrFun hleft i
        exact this
      · rw [Fin.append_right]
        rfl
    have hdeg_eq : additiveFastDegree (fun i => (μ i).val) = ∑ j, (residualRightPart (fun i => (μ i).val)) j := by
      conv => lhs; rw [heq]
      exact additiveFastDegree_pure S (residualRightPart (fun i => (μ i).val))
    rw [← hdeg_eq]
    exact hdeg

open Classical in
private lemma pure_row_sum_degree_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    ∀ L : ℕ, ∀ u : Finset (Fin S.right.count → ℕ),
      (∀ n ∈ u, ∑ j, n j ≤ L) →
      ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
        2 * C₀ * S.field.bound *
          ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  let Z := 2 * C₀ * S.field.bound *
    ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)
  let w : Fin (S.left.count + S.right.count) → ℝ :=
    Fin.append (0 : Fin S.left.count → ℝ) (fun _ => y)
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · dsimp [w]
      rw [Fin.append_left]
      exact le_rfl
    · dsimp [w]
      rw [Fin.append_right]
      exact hy.le
  have hwc : ∀ j, 2 * residualCauchyConstant S * w j ≤ S.profileRadius := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · dsimp [w]
      rw [Fin.append_left]
      dsimp
      rw [mul_zero]
      exact S.profileRadius_positive.le
    · dsimp [w]
      rw [Fin.append_right]
      exact hyc
  have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius :=
    pure_row_hZc S C₀ y hC₀ hy.le hyc hsmall
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u hu
    let β : AdditiveFastIndex S → ℝ := fun ν =>
      if residualLeftPart ν = 0 ∧ additiveFastDegree ν < L then
        (residualRecursiveBound S J cauchy ν).1
      else 0
    have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
      intro ν
      dsimp [β]
      split_ifs
      · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
      · rfl
    have hZ : MvPolynomial.eval w (realFastPolynomial L β) ≤ Z :=
      eval_realFastPolynomial_pure_le_Z S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall L ih β rfl
    let CompPoly := (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial L β)) (realFastPolynomial L (residualFieldMajorant S))
    have heval_comp : MvPolynomial.eval w CompPoly ≤
        2 * S.field.bound * ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
      have h := eval_residualComposition_le S L β hβ_nonneg w hw_nonneg hwc Z hZ hZc
      rw [prod_one_sub_pure_weights S y] at h
      exact h
    let f_idx : (Fin S.right.count → ℕ) → (Fin (S.left.count + S.right.count) →₀ ℕ) :=
      fun n => Finsupp.equivFunOnFinite.symm (Fin.append (0 : Fin S.left.count → ℕ) n)
    have hinj_f : Set.InjOn f_idx (↑u : Set (Fin S.right.count → ℕ)) := by
      intro n₁ _ n₂ _ heq
      have h_app : Fin.append (0 : Fin S.left.count → ℕ) n₁ = Fin.append (0 : Fin S.left.count → ℕ) n₂ := by
        have := congrArg Finsupp.equivFunOnFinite heq
        exact this
      ext j
      have := congrFun h_app (Fin.natAdd S.left.count j)
      rw [Fin.append_right, Fin.append_right] at this
      exact this
    have hterm_prod : ∀ n ∈ u, y ^ (∑ j, n j) = ∏ j, w j ^ (f_idx n j) := by
      intro n _
      dsimp [f_idx]
      exact (pure_weights_prod_eq_pow_sum S y n).symm
    have hsum_rew : (∑ n ∈ u, CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) =
        ∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ j, w j ^ a j := by
      have hcongr : (∑ n ∈ u, CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) =
          ∑ n ∈ u, CompPoly.coeff (f_idx n) * ∏ j, w j ^ (f_idx n j) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hterm_prod n hn]
      rw [hcongr]
      exact (Finset.sum_image (f := fun a => CompPoly.coeff a * ∏ j, w j ^ a j) hinj_f).symm
    have hsum_le_eval : (∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ j, w j ^ a j) ≤
        MvPolynomial.eval w CompPoly :=
      sum_coeff_mul_le_eval CompPoly (fun a => compPoly_coeff_nonneg S L β hβ_nonneg a) w hw_nonneg (u.image f_idx)
    have hterm_le : ∀ n ∈ u,
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
          C₀ * (CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) := by
      intro n hn
      let μ := Fin.append (0 : Fin S.left.count → ℕ) n
      have hμ_left : residualLeftPart μ = 0 := by
        ext i
        dsimp [residualLeftPart, μ]
        rw [Fin.append_left]
        rfl
      have hμ_deg : additiveFastDegree μ ≤ L := by
        dsimp [μ]
        rw [additiveFastDegree_pure]
        exact hu n hn
      let β_prev : AdditiveFastIndex S → ℝ := fun ν =>
        if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_prev_nonneg : ∀ ν, 0 ≤ β_prev ν := by
        intro ν
        dsimp [β_prev]
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · rfl
      have hβ_mono : ∀ ν, β_prev ν ≤ β ν := by
        intro ν
        dsimp [β_prev, β]
        by_cases hlt : ν < μ
        · rw [if_pos hlt]
          have hν_left : residualLeftPart ν = 0 := residualLeftPart_eq_zero_of_lt hμ_left hlt
          have hν_deg_lt : additiveFastDegree ν < additiveFastDegree μ :=
            additiveFastDegree_lt_of_lt hlt
          have hdeg_lt_L : additiveFastDegree ν < L := lt_of_lt_of_le hν_deg_lt hμ_deg
          have hcond : residualLeftPart ν = 0 ∧ additiveFastDegree ν < L := ⟨hν_left, hdeg_lt_L⟩
          rw [if_pos hcond]
        · rw [if_neg hlt]
          by_cases hcond : residualLeftPart ν = 0 ∧ additiveFastDegree ν < L
          · rw [if_pos hcond]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
          · rw [if_neg hcond]
      have hmono := (residual_majorants_mono S β_prev β (fun _ => 0) (fun _ => 0)
        hβ_prev_nonneg hβ_mono (fun _ => le_rfl) (fun _ => le_rfl) μ L hμ_deg).1
      have hfst_le := residualRecursiveBound_pure_row_fst_le S J cauchy hJ hc C₀ hC₀ hJpure n
      have hcomp_le : (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤ C₀ * CompPoly.coeff (f_idx n) := by
        have h_mul := mul_le_mul_of_nonneg_left hmono hC₀
        exact hfst_le.trans h_mul
      have hy_pow_nonneg : 0 ≤ y ^ (∑ j, n j) := pow_nonneg hy.le _
      have h_mul2 := mul_le_mul_of_nonneg_left hcomp_le hy_pow_nonneg
      calc y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1
        _ ≤ y ^ (∑ j, n j) * (C₀ * CompPoly.coeff (f_idx n)) := h_mul2
        _ = C₀ * (CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) := by ring
    calc ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1
      _ ≤ ∑ n ∈ u, C₀ * (CompPoly.coeff (f_idx n) * y ^ (∑ j, n j)) :=
        Finset.sum_le_sum hterm_le
      _ = C₀ * ∑ n ∈ u, CompPoly.coeff (f_idx n) * y ^ (∑ j, n j) := by
        rw [← Finset.mul_sum]
      _ = C₀ * ∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ j, w j ^ a j := by
        rw [hsum_rew]
      _ ≤ C₀ * MvPolynomial.eval w CompPoly :=
        mul_le_mul_of_nonneg_left hsum_le_eval hC₀
      _ ≤ C₀ * (2 * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) :=
        mul_le_mul_of_nonneg_left heval_comp hC₀
      _ = Z := by
        dsimp [Z]
        ring

private lemma pure_row_sum_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (u : Finset (Fin S.right.count → ℕ)) :
    ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  let L := ∑ n ∈ u, ∑ j, n j
  have hL : ∀ n ∈ u, ∑ j, n j ≤ L := fun n hn =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
  exact pure_row_sum_degree_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall L u hL

private lemma pure_row_summable_and_le (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    Summable (fun n : Fin S.right.count → ℕ =>
      y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) ∧
    (∑' n : Fin S.right.count → ℕ,
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  have hnonneg : ∀ n : Fin S.right.count → ℕ,
      0 ≤ y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1 := fun n =>
    mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc _).1
  have hbound := pure_row_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

private def blockWeights (S : AdditiveBSpec) (e y : ℝ) :
    Fin (S.left.count + S.right.count) → ℝ :=
  Fin.append (fun _ => e) (fun _ => y)

private lemma blockWeights_nonneg (S : AdditiveBSpec) (e y : ℝ)
    (he : 0 ≤ e) (hy : 0 ≤ y) (j : Fin (S.left.count + S.right.count)) :
    0 ≤ blockWeights S e y j := by
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · dsimp [blockWeights]
    rw [Fin.append_left]
    exact he
  · dsimp [blockWeights]
    rw [Fin.append_right]
    exact hy

private lemma blockWeights_cauchy_le (S : AdditiveBSpec) (e y : ℝ)
    (hey : e ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (j : Fin (S.left.count + S.right.count)) :
    2 * residualCauchyConstant S * blockWeights S e y j ≤ S.profileRadius := by
  have hc := cauchy_constant_pos S
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
  · dsimp [blockWeights]
    rw [Fin.append_left]
    have : 2 * residualCauchyConstant S * e ≤ 2 * residualCauchyConstant S * y :=
      mul_le_mul_of_nonneg_left hey (by positivity)
    exact this.trans hyc
  · dsimp [blockWeights]
    rw [Fin.append_right]
    exact hyc

private lemma blockWeights_prod (S : AdditiveBSpec) (e y : ℝ) (μ : AdditiveFastIndex S) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S e y i) ^ μ i =
      e ^ (∑ i, residualLeftPart μ i) * y ^ (∑ j, residualRightPart μ j) := by
  dsimp [blockWeights]
  rw [Fin.prod_univ_add]
  have hleft : ∏ i : Fin S.left.count,
      (Fin.append (fun _ => e) (fun _ => y) (Fin.castAdd S.right.count i)) ^
        μ (Fin.castAdd S.right.count i) = e ^ (∑ i, residualLeftPart μ i) := by
    have : ∀ i : Fin S.left.count,
        (Fin.append (fun _ => e) (fun _ => y) (Fin.castAdd S.right.count i)) ^
          μ (Fin.castAdd S.right.count i) = e ^ residualLeftPart μ i := by
      intro i
      rw [Fin.append_left]
      rfl
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (residualLeftPart μ) e
  have hright : ∏ j : Fin S.right.count,
      (Fin.append (fun _ => e) (fun _ => y) (Fin.natAdd S.left.count j)) ^
        μ (Fin.natAdd S.left.count j) = y ^ (∑ j, residualRightPart μ j) := by
    have : ∀ j : Fin S.right.count,
        (Fin.append (fun _ => e) (fun _ => y) (Fin.natAdd S.left.count j)) ^
          μ (Fin.natAdd S.left.count j) = y ^ residualRightPart μ j := by
      intro j
      rw [Fin.append_right]
      rfl
    simp_rw [this]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (residualRightPart μ) y
  rw [hleft, hright]

private lemma blockWeights_prod_append (S : AdditiveBSpec) (e y : ℝ)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    ∏ i : Fin (S.left.count + S.right.count),
      (blockWeights S e y i) ^ (Fin.append m n i) =
      e ^ (∑ i, m i) * y ^ (∑ j, n j) := by
  rw [blockWeights_prod]
  have hleft : residualLeftPart (Fin.append m n) = m := by
    ext i
    dsimp [residualLeftPart]
    rw [Fin.append_left]
  have hright : residualRightPart (Fin.append m n) = n := by
    ext j
    dsimp [residualRightPart]
    rw [Fin.append_right]
  rw [hleft, hright]

private lemma append_residualParts (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

private lemma blockWeights_prod_of_left_zero (S : AdditiveBSpec) (e y : ℝ)
    (μ : AdditiveFastIndex S) (hμ : residualLeftPart μ = 0) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S e y i) ^ μ i =
      y ^ (∑ j, residualRightPart μ j) := by
  rw [blockWeights_prod, hμ]
  dsimp
  have : ∑ i : Fin S.left.count, (0 : ℕ) = 0 := Finset.sum_const_zero
  rw [this, pow_zero, one_mul]

private def blockPhi (S : AdditiveBSpec) (y : ℝ) : ℝ :=
  (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) - 1

private lemma blockPhi_bound (S : AdditiveBSpec) (e y : ℝ)
    (he : 0 ≤ e) (hey : e ≤ y)
    (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius) :
    (∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹) - 1 ≤
    blockPhi S y := by
  have hc := cauchy_constant_pos S
  have hρ := S.profileRadius_positive
  have hy_half : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hsub_pos : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by
    linarith
  have hfactor_le : ∀ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹ ≤
      (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := by
    intro j
    have hw_le : blockWeights S e y j ≤ y := by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · dsimp [blockWeights]
        rw [Fin.append_left]
        exact hey
      · dsimp [blockWeights]
        rw [Fin.append_right]
    have hterm_le : residualCauchyConstant S * blockWeights S e y j / S.profileRadius ≤
        residualCauchyConstant S * y / S.profileRadius := by
      refine div_le_div_of_nonneg_right ?_ hρ.le
      exact mul_le_mul_of_nonneg_left hw_le hc.le
    have hsub_w_pos : 0 < 1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by
      calc 0 < 1 - residualCauchyConstant S * y / S.profileRadius := hsub_pos
        _ ≤ 1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by linarith
    have hsub_le : 1 - residualCauchyConstant S * y / S.profileRadius ≤
        1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by linarith
    exact (inv_le_inv₀ hsub_w_pos hsub_pos).mpr hsub_le
  have hfactor_nonneg : ∀ j : Fin (S.left.count + S.right.count),
      0 ≤ (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹ := by
    intro j
    have hw_le : blockWeights S e y j ≤ y := by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · dsimp [blockWeights]; rw [Fin.append_left]; exact hey
      · dsimp [blockWeights]; rw [Fin.append_right]
    have : 0 < 1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius := by
      have : residualCauchyConstant S * blockWeights S e y j / S.profileRadius ≤ 1 / 2 := by
        calc residualCauchyConstant S * blockWeights S e y j / S.profileRadius
          _ ≤ residualCauchyConstant S * y / S.profileRadius := by
            refine div_le_div_of_nonneg_right ?_ hρ.le
            exact mul_le_mul_of_nonneg_left hw_le hc.le
          _ ≤ 1 / 2 := hy_half
      linarith
    positivity
  have hprod_le : ∏ j : Fin (S.left.count + S.right.count),
      (1 - residualCauchyConstant S * blockWeights S e y j / S.profileRadius)⁻¹ ≤
      ∏ j : Fin (S.left.count + S.right.count),
        (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ :=
    Finset.prod_le_prod₀ (fun j _ => hfactor_nonneg j) (fun j _ => hfactor_le j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
  dsimp [blockPhi]
  linarith

open Classical in
private lemma eval_realFastPolynomial_block_le_Z (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ)
    (m : Fin S.left.count → ℕ) (e y : ℝ)
    (Z : ℝ) (hZ_nonneg : 0 ≤ Z)
    (L : ℕ)
    (ih : ∀ L' < L, ∀ u : Finset (AdditiveFastIndex S),
      (∀ μ ∈ u, residualLeftPart μ ≤ m ∧ additiveFastDegree μ ≤ L') →
      ∑ μ ∈ u, (∏ i, blockWeights S e y i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤ Z)
    (β : AdditiveFastIndex S → ℝ)
    (hβ : β = fun ν => if residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L then
      (residualRecursiveBound S J cauchy ν).1 else 0) :
    MvPolynomial.eval (blockWeights S e y) (realFastPolynomial L β) ≤ Z := by
  let w := blockWeights S e y
  by_cases hL0 : L = 0
  · subst hL0
    have hβ0 : β = fun _ => 0 := by
      ext ν
      rw [hβ]
      dsimp
      have : ¬(additiveFastDegree ν < 0) := by omega
      simp [this]
    rw [hβ0, realFastPolynomial_zero, map_zero]
    exact hZ_nonneg
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    let L' := L - 1
    have hL' : L' < L := Nat.sub_lt hLpos (by omega)
    rw [eval_realFastPolynomial_eq]
    let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ L)
    have hterm : ∀ μ ∈ s, β (fun i => (μ i).val) * ∏ i, w i ^ (μ i).val =
        if residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L' then
          (∏ i, w i ^ (μ i).val) *
            (residualRecursiveBound S J cauchy (fun i => (μ i).val)).1
        else 0 := by
      intro μ _
      rw [hβ]
      dsimp
      have hdeg_iff : additiveFastDegree (fun i => (μ i).val) < L ↔ additiveFastDegree (fun i => (μ i).val) ≤ L' := by
        dsimp [L']
        omega
      have hcond_iff : (residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) < L) ↔
          (residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L') := by
        rw [hdeg_iff]
      by_cases hcond : residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L'
      · have hcond_old : residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) < L :=
          hcond_iff.mpr hcond
        rw [if_pos hcond_old, if_pos hcond, mul_comm]
      · have hcond_old : ¬(residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) < L) := by
          intro h
          exact hcond (hcond_iff.mp h)
        rw [if_neg hcond_old, if_neg hcond, zero_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter]
    let s_good := s.filter (fun μ => residualLeftPart (fun i => (μ i).val) ≤ m ∧ additiveFastDegree (fun i => (μ i).val) ≤ L')
    let to_idx : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → AdditiveFastIndex S :=
      fun μ => fun i => (μ i).val
    let u := s_good.image to_idx
    have hginj : Set.InjOn to_idx (↑s_good : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
      intro μ₁ _ μ₂ _ heq
      funext i
      exact Fin.ext (congrFun heq i)
    have hsum_eq : (∑ μ ∈ s_good, (∏ i, w i ^ (μ i).val) * (residualRecursiveBound S J cauchy (to_idx μ)).1) =
        ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 := by
      dsimp [u]
      exact (Finset.sum_image (f := fun μ => (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) hginj).symm
    change (∑ μ ∈ s_good, (∏ i, w i ^ (μ i).val) * (residualRecursiveBound S J cauchy (to_idx μ)).1) ≤ Z
    rw [hsum_eq]
    refine ih L' hL' u ?_
    intro μ hμ
    rw [Finset.mem_image] at hμ
    rcases hμ with ⟨μ', hμ', rfl⟩
    rw [Finset.mem_filter] at hμ'
    exact hμ'.2

private def blockSndSupport (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) : Finset (AdditiveFastIndex S) :=
  let K := ∑ i, S.left.weight i * m i
  let s_left : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun i => Finset.Iic (m i))
  let s_right : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic K)
  (s_left ×ˢ s_right).image (fun p => Fin.append p.1 p.2)

open Classical in
private lemma residualRecursiveBound_snd_of_not_mem_blockSndSupport
    (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (m : Fin S.left.count → ℕ) (μ : AdditiveFastIndex S)
    (hleft : residualLeftPart μ ≤ m)
    (hnot : μ ∉ blockSndSupport S m) :
    (residualRecursiveBound S J cauchy μ).2 = 0 := by
  let K := ∑ i, S.left.weight i * m i
  have hleft_charge : additiveLeftCharge S μ ≤ K := by
    dsimp [additiveLeftCharge, K]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.mul_le_mul_left (S.left.weight i) (hleft i)
  have hmem_left : residualLeftPart μ ∈ Fintype.piFinset (fun i => Finset.Iic (m i)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    exact hleft i
  have hnot_right : residualRightPart μ ∉ Fintype.piFinset (fun _ : Fin S.right.count => Finset.Iic K) := by
    intro hmem_right
    apply hnot
    dsimp [blockSndSupport, K]
    rw [Finset.mem_image]
    refine ⟨(residualLeftPart μ, residualRightPart μ), ?_, append_residualParts S μ⟩
    rw [Finset.mem_product]
    exact ⟨hmem_left, hmem_right⟩
  rw [Fintype.mem_piFinset] at hnot_right
  push Not at hnot_right
  rcases hnot_right with ⟨j, hj⟩
  rw [Finset.mem_Iic] at hj
  have hj_gt : K < residualRightPart μ j := by omega
  have hpos : 0 < S.right.weight j := S.right.positive j
  have hle : residualRightPart μ j ≤ S.right.weight j * residualRightPart μ j := by
    have h1 : 1 ≤ S.right.weight j := hpos
    calc residualRightPart μ j = 1 * residualRightPart μ j := by rw [one_mul]
      _ ≤ S.right.weight j * residualRightPart μ j := Nat.mul_le_mul_right _ h1
  have hsum_le : S.right.weight j * residualRightPart μ j ≤ ∑ j', S.right.weight j' * residualRightPart μ j' :=
    Finset.single_le_sum (f := fun j' => S.right.weight j' * residualRightPart μ j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hright_gt : K < additiveRightCharge S μ := by
    calc K < residualRightPart μ j := hj_gt
      _ ≤ S.right.weight j * residualRightPart μ j := hle
      _ ≤ additiveRightCharge S μ := hsum_le
  have himbal : additiveImbalance S μ ≠ 0 := by
    dsimp [additiveImbalance]
    intro heq
    omega
  have hbound_eq := WellFounded.fix_eq (wellFounded_lt (α := AdditiveFastIndex S))
    (fun μ rec =>
      let β : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
      let βc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (residualCompositionMajorant S β μ + cauchy μ * residualDriftMajorant S β βc μ)
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionMajorant S β μ else 0))
    μ
  dsimp [residualRecursiveBound]
  rw [hbound_eq]
  dsimp
  have hcond : ¬(additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ) := by
    intro h
    exact himbal h.1
  simp [hcond]

private lemma sum_residualLeftPart_pos_of_snd_ne_zero (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (h2 : (residualRecursiveBound S J cauchy μ).2 ≠ 0) :
    1 ≤ ∑ i, residualLeftPart μ i := by
  have hne : residualLeftPart μ ≠ 0 := by
    intro h0
    exact h2 (residualRecursiveBound_snd_of_left_zero S J cauchy μ h0)
  have : ∃ i, residualLeftPart μ i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext i
    exact hzero i
  rcases this with ⟨i, hi⟩
  have hpos : 1 ≤ residualLeftPart μ i := Nat.pos_of_ne_zero hi
  have hsum : residualLeftPart μ i ≤ ∑ j, residualLeftPart μ j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hpos.trans hsum

private lemma blockWeights_prod_le_mul_y (S : AdditiveBSpec) (e y : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hy : 0 ≤ y) (μ : AdditiveFastIndex S)
    (h1 : 1 ≤ ∑ i, residualLeftPart μ i) :
    ∏ i : Fin (S.left.count + S.right.count), (blockWeights S e y i) ^ μ i ≤
      e * y ^ (∑ j, residualRightPart μ j) := by
  rw [blockWeights_prod]
  have he_pow : e ^ (∑ i, residualLeftPart μ i) ≤ e := by
    have h := pow_le_pow_of_le_one he he1 h1
    rwa [pow_one] at h
  exact mul_le_mul_of_nonneg_right he_pow (pow_nonneg hy _)

open Classical in
private lemma eval_realFastPolynomial_block_snd_le (S : AdditiveBSpec)
    (J cauchy : AdditiveFastIndex S → ℝ) (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ)
    (m : Fin S.left.count → ℕ) (e y : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hy : 0 ≤ y) (L : ℕ) :
    MvPolynomial.eval (blockWeights S e y) (realFastPolynomial L
      (fun ν => if ν ∈ blockSndSupport S m then (residualRecursiveBound S J cauchy ν).2 else 0)) ≤
      e * ∑ μ ∈ blockSndSupport S m, y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).2 := by
  let w := blockWeights S e y
  let βc : AdditiveFastIndex S → ℝ := fun ν =>
    if ν ∈ blockSndSupport S m then (residualRecursiveBound S J cauchy ν).2 else 0
  rw [eval_realFastPolynomial_eq]
  let s := (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (L + 1))).filter
    (fun μ => (∑ i, (μ i).val) ≤ L)
  let to_idx : (Fin (S.left.count + S.right.count) → Fin (L + 1)) → AdditiveFastIndex S :=
    fun μ => fun i => (μ i).val
  have hginj : Set.InjOn to_idx (↑s : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) := by
    intro μ₁ _ μ₂ _ heq
    funext i
    exact Fin.ext (congrFun heq i)
  have hterm : ∀ μ ∈ s, βc (to_idx μ) * ∏ i, w i ^ (to_idx μ i) =
      if to_idx μ ∈ blockSndSupport S m ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0 then
        (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)
      else 0 := by
    intro μ _
    dsimp [βc]
    by_cases hcond : to_idx μ ∈ blockSndSupport S m ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0
    · rw [if_pos hcond, if_pos hcond.1]
    · rw [if_neg hcond]
      by_cases hmem : to_idx μ ∈ blockSndSupport S m
      · rw [if_pos hmem]
        have : (residualRecursiveBound S J cauchy (to_idx μ)).2 = 0 := by
          by_contra hne
          exact hcond ⟨hmem, hne⟩
        rw [this, zero_mul]
      · rw [if_neg hmem, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  let s_supp := s.filter (fun μ => to_idx μ ∈ blockSndSupport S m ∧ (residualRecursiveBound S J cauchy (to_idx μ)).2 ≠ 0)
  have hle_term : ∀ μ ∈ s_supp,
      (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i) ≤
        e * (y ^ (∑ j, residualRightPart (to_idx μ) j) * (residualRecursiveBound S J cauchy (to_idx μ)).2) := by
    intro μ hμ
    rw [Finset.mem_filter] at hμ
    have hpos := sum_residualLeftPart_pos_of_snd_ne_zero S J cauchy (to_idx μ) hμ.2.2
    have hw_le := blockWeights_prod_le_mul_y S e y he he1 hy (to_idx μ) hpos
    have h2_nonneg := (residualRecursiveBound_nonneg S J cauchy hJ hc (to_idx μ)).2
    calc (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)
      _ ≤ (residualRecursiveBound S J cauchy (to_idx μ)).2 * (e * y ^ (∑ j, residualRightPart (to_idx μ) j)) :=
        mul_le_mul_of_nonneg_left hw_le h2_nonneg
      _ = e * (y ^ (∑ j, residualRightPart (to_idx μ) j) * (residualRecursiveBound S J cauchy (to_idx μ)).2) := by ring
  have hsum1 : (∑ μ ∈ s_supp, (residualRecursiveBound S J cauchy (to_idx μ)).2 * ∏ i, w i ^ (to_idx μ i)) ≤
      ∑ μ ∈ s_supp, e * (y ^ (∑ j, residualRightPart (to_idx μ) j) * (residualRecursiveBound S J cauchy (to_idx μ)).2) :=
    Finset.sum_le_sum hle_term
  have hinj_supp : Set.InjOn to_idx (↑s_supp : Set (Fin (S.left.count + S.right.count) → Fin (L + 1))) :=
    fun μ₁ h₁ μ₂ h₂ heq => hginj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq
  let g := fun ν => e * (y ^ (∑ j, residualRightPart ν j) * (residualRecursiveBound S J cauchy ν).2)
  have hsum_eq_img : (∑ μ ∈ s_supp, g (to_idx μ)) = ∑ ν ∈ s_supp.image to_idx, g ν :=
    (Finset.sum_image hinj_supp).symm
  change (∑ μ ∈ s_supp, _) ≤ ∑ μ ∈ s_supp, g (to_idx μ) at hsum1
  rw [hsum_eq_img] at hsum1
  have hsub : s_supp.image to_idx ⊆ blockSndSupport S m := by
    intro ν hν
    rw [Finset.mem_image] at hν
    rcases hν with ⟨μ, hμ, rfl⟩
    rw [Finset.mem_filter] at hμ
    exact hμ.2.1
  have hnonneg_term : ∀ ν,
      0 ≤ e * (y ^ (∑ j, residualRightPart ν j) * (residualRecursiveBound S J cauchy ν).2) := fun ν =>
    mul_nonneg he (mul_nonneg (pow_nonneg hy _) (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2)
  have hsum2 : (∑ ν ∈ s_supp.image to_idx, g ν) ≤ ∑ ν ∈ blockSndSupport S m, g ν :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ν _ _ => hnonneg_term ν)
  have hsum3 : (∑ ν ∈ blockSndSupport S m, g ν) =
      e * ∑ ν ∈ blockSndSupport S m, y ^ (∑ j, residualRightPart ν j) * (residualRecursiveBound S J cauchy ν).2 := by
    dsimp [g]
    rw [← Finset.mul_sum]
  exact hsum1.trans (hsum2.trans_eq hsum3)

private def blockInitialSet (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) (N : ℕ) : Finset (AdditiveFastIndex S) :=
  let s_left : Finset (Fin S.left.count → ℕ) := Fintype.piFinset (fun i => Finset.Iic (m i))
  let s_right : Finset (Fin S.right.count → ℕ) := Fintype.piFinset (fun _ => Finset.Iic N)
  ((s_left ×ˢ s_right).image (fun p => Fin.append p.1 p.2)).filter
    (fun μ => residualLeftPart μ ≠ 0 ∧ ∑ j, residualRightPart μ j < N)

private lemma mem_blockInitialSet_of_conditions (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (N : ℕ) (μ : AdditiveFastIndex S)
    (hleft : residualLeftPart μ ≤ m) (hne : residualLeftPart μ ≠ 0)
    (hdeg : ∑ j, residualRightPart μ j < N) :
    μ ∈ blockInitialSet S m N := by
  dsimp [blockInitialSet]
  rw [Finset.mem_filter]
  refine ⟨?_, ⟨hne, hdeg⟩⟩
  rw [Finset.mem_image]
  refine ⟨(residualLeftPart μ, residualRightPart μ), ?_, append_residualParts S μ⟩
  rw [Finset.mem_product]
  refine ⟨?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    exact hleft i
  · rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Iic]
    dsimp
    have hj : residualRightPart μ j ≤ ∑ j', residualRightPart μ j' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma sum_residualLeftPart_pos_of_mem_blockInitialSet (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (N : ℕ) (μ : AdditiveFastIndex S)
    (hμ : μ ∈ blockInitialSet S m N) :
    1 ≤ ∑ i, residualLeftPart μ i := by
  dsimp [blockInitialSet] at hμ
  rw [Finset.mem_filter] at hμ
  have hne := hμ.2.1
  have : ∃ i, residualLeftPart μ i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext i
    exact hzero i
  rcases this with ⟨i, hi⟩
  have hpos : 1 ≤ residualLeftPart μ i := Nat.pos_of_ne_zero hi
  have hsum : residualLeftPart μ i ≤ ∑ j, residualLeftPart μ j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hpos.trans hsum

open Classical in
private lemma block_row_summable (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (hJrow : ∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualLeftPart μ ≤ m → N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε)
    (hcrow : ∀ m : Fin S.left.count → ℕ, ∃ C : ℝ, ∀ μ, residualLeftPart μ ≤ m → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S)
    (m : Fin S.left.count → ℕ) :
    Summable (fun n : Fin S.right.count → ℕ =>
      y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) := by
  rcases hcrow m with ⟨C₁, hC₁⟩
  let C₁' := max 0 C₁
  have hC₁' : ∀ μ, residualLeftPart μ ≤ m → cauchy μ ≤ C₁' := fun μ hμ =>
    (hC₁ μ hμ).trans (le_max_right 0 C₁)
  have hC₁'_nonneg : 0 ≤ C₁' := le_max_left 0 C₁
  have hc_pos := cauchy_constant_pos S
  have hr_pos := S.stateRadius_positive
  let Z := S.stateRadius / (2 * residualCauchyConstant S)
  have hZ_pos : 0 < Z := div_pos hr_pos (mul_pos (by linarith) hc_pos)
  have hZ_nonneg : 0 ≤ Z := hZ_pos.le
  have hZc : 2 * residualCauchyConstant S * Z ≤ S.stateRadius := by
    dsimp [Z]
    rw [mul_div_cancel₀ _ (by positivity)]
  let M_snd := ∑ μ ∈ blockSndSupport S m, y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).2
  have hM_snd_nonneg : 0 ≤ M_snd :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).2
  let M_comp := 2 * S.field.bound * blockPhi S y
  have hM_comp_nonneg : 0 ≤ M_comp := by
    have hb_nonneg : 0 ≤ 2 * S.field.bound := mul_nonneg (by linarith) S.field.bound_positive.le
    refine mul_nonneg hb_nonneg ?_
    have hdiv : residualCauchyConstant S * y / S.profileRadius ≤ 1 / 2 := by
      rw [div_le_iff₀ S.profileRadius_positive]
      linarith
    have hsub : 0 < 1 - residualCauchyConstant S * y / S.profileRadius := by linarith
    have hsub_le : 1 - residualCauchyConstant S * y / S.profileRadius ≤ 1 := by
      have : 0 ≤ residualCauchyConstant S * y / S.profileRadius := div_nonneg (mul_nonneg hc_pos.le hy.le) S.profileRadius_positive.le
      linarith
    have hinv : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ := one_le_inv₀ hsub |>.mpr hsub_le
    have hpow : 1 ≤ (1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ (S.left.count + S.right.count) := one_le_pow₀ hinv
    dsimp [blockPhi]
    linarith
  let M_tail := M_comp + C₁' * Z * y * M_snd
  have hM_tail_nonneg : 0 ≤ M_tail := by
    refine add_nonneg hM_comp_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₁'_nonneg hZ_nonneg) hy.le) hM_snd_nonneg)
  let ε := (Z / 8) / (M_tail + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  have hε_mul : ε * M_tail ≤ Z / 8 := by
    calc ε * M_tail
      _ = (M_tail / (M_tail + 1)) * (Z / 8) := by ring
      _ ≤ 1 * (Z / 8) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by linarith)
      _ = Z / 8 := one_mul _
  rcases hJrow m ε hε_pos with ⟨N, hN⟩
  let K₀ := ∑ μ ∈ blockInitialSet S m N, y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1
  have hK₀_nonneg : 0 ≤ K₀ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
  let e := min y (min 1 ((Z / 8) / (K₀ + 1)))
  have he_pos : 0 < e := lt_min hy (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
  have he_le_y : e ≤ y := min_le_left y _
  have he_le_one : e ≤ 1 := (min_le_right y _).trans (min_le_left 1 _)
  have he_le_div : e ≤ (Z / 8) / (K₀ + 1) := (min_le_right y _).trans (min_le_right 1 _)
  have he_mul : e * K₀ ≤ Z / 8 := by
    calc e * K₀
      _ ≤ ((Z / 8) / (K₀ + 1)) * K₀ := mul_le_mul_of_nonneg_right he_le_div hK₀_nonneg
      _ = (K₀ / (K₀ + 1)) * (Z / 8) := by ring
      _ ≤ 1 * (Z / 8) := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by linarith)
      _ = Z / 8 := one_mul _
  let w := blockWeights S e y
  have hw_nonneg : ∀ j, 0 ≤ w j := blockWeights_nonneg S e y he_pos.le hy.le
  have hwc : ∀ j, 2 * residualCauchyConstant S * w j ≤ S.profileRadius :=
    blockWeights_cauchy_le S e y he_le_y hyc
  have hdeg : ∀ L : ℕ, ∀ u : Finset (AdditiveFastIndex S),
      (∀ μ ∈ u, residualLeftPart μ ≤ m ∧ additiveFastDegree μ ≤ L) →
      ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤ Z := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro u hu
      let β : AdditiveFastIndex S → ℝ := fun ν =>
        if residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L then
          (residualRecursiveBound S J cauchy ν).1 else 0
      have hβ_nonneg : ∀ ν, 0 ≤ β ν := by
        intro ν
        dsimp [β]
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
        · rfl
      have hZ_poly : MvPolynomial.eval w (realFastPolynomial L β) ≤ Z :=
        eval_realFastPolynomial_block_le_Z S J cauchy m e y Z hZ_nonneg L ih β rfl
      let CompPoly := (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
            else realFastPolynomial L β)) (realFastPolynomial L (residualFieldMajorant S))
      have heval_comp : MvPolynomial.eval w CompPoly ≤ M_comp := by
        have hcomp_le := eval_residualComposition_le S L β hβ_nonneg w hw_nonneg hwc Z hZ_poly hZc
        have hphi_le := blockPhi_bound S e y he_pos.le he_le_y hyc
        have hb_nonneg : 0 ≤ 2 * S.field.bound := mul_nonneg (by linarith) S.field.bound_positive.le
        calc MvPolynomial.eval w CompPoly
          _ ≤ 2 * S.field.bound * ((∏ j, (1 - residualCauchyConstant S * w j / S.profileRadius)⁻¹) - 1) := hcomp_le
          _ ≤ 2 * S.field.bound * blockPhi S y := mul_le_mul_of_nonneg_left hphi_le hb_nonneg
          _ = M_comp := rfl
      let βc' : AdditiveFastIndex S → ℝ := fun ν =>
        if ν ∈ blockSndSupport S m then (residualRecursiveBound S J cauchy ν).2 else 0
      have hβc'_nonneg : ∀ ν, 0 ≤ βc' ν := by
        intro ν
        dsimp [βc']
        split_ifs
        · exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
        · rfl
      let P_drift := realFastPolynomial L β * realFastPolynomial L βc'
      have heval_drift : MvPolynomial.eval w P_drift ≤ Z * (e * M_snd) := by
        dsimp [P_drift]
        rw [map_mul]
        have hsnd_le := eval_realFastPolynomial_block_snd_le S J cauchy hJ hc m e y he_pos.le he_le_one hy.le L
        have heval_βc'_nonneg : 0 ≤ MvPolynomial.eval w (realFastPolynomial L βc') := by
          rw [eval_realFastPolynomial_eq]
          refine Finset.sum_nonneg fun ν _ => mul_nonneg (hβc'_nonneg _) ?_
          exact Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
        exact mul_le_mul hZ_poly hsnd_le heval_βc'_nonneg hZ_nonneg
      let f_idx : AdditiveFastIndex S → (Fin (S.left.count + S.right.count) →₀ ℕ) :=
        fun μ => Finsupp.equivFunOnFinite.symm μ
      have hinj_f : Set.InjOn f_idx (↑u : Set (AdditiveFastIndex S)) :=
        fun _ _ _ _ heq => Finsupp.equivFunOnFinite.symm.injective heq
      have hcomp_sum : ∑ μ ∈ u, CompPoly.coeff (f_idx μ) * ∏ i, w i ^ μ i ≤ M_comp := by
        have hle := (sum_coeff_mul_le_eval CompPoly (fun a => compPoly_coeff_nonneg S L β hβ_nonneg a) w hw_nonneg (u.image f_idx)).trans heval_comp
        have hsum_eq : (∑ a ∈ u.image f_idx, CompPoly.coeff a * ∏ i, w i ^ a i) =
            ∑ μ ∈ u, CompPoly.coeff (f_idx μ) * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image hinj_f]
          rfl
        rwa [hsum_eq] at hle
      have hdrift_coeff_nonneg : ∀ a, 0 ≤ P_drift.coeff a := fun a =>
        coeff_mul_nonneg (realFastPolynomial L β) (realFastPolynomial L βc')
          (fun a => realFastPolynomial_coeff_nonneg L β hβ_nonneg a)
          (fun a => realFastPolynomial_coeff_nonneg L βc' hβc'_nonneg a) a
      have hdrift_sum : ∑ μ ∈ u, P_drift.coeff (f_idx μ) * ∏ i, w i ^ μ i ≤ Z * (e * M_snd) := by
        have hle := (sum_coeff_mul_le_eval P_drift hdrift_coeff_nonneg w hw_nonneg (u.image f_idx)).trans heval_drift
        have hsum_eq : (∑ a ∈ u.image f_idx, P_drift.coeff a * ∏ i, w i ^ a i) =
            ∑ μ ∈ u, P_drift.coeff (f_idx μ) * ∏ i, w i ^ μ i := by
          rw [Finset.sum_image hinj_f]
          rfl
        rwa [hsum_eq] at hle
      have hterm_le : ∀ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
          J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
        intro μ hμ
        let β_prev : AdditiveFastIndex S → ℝ := fun ν =>
          if ν < μ then (residualRecursiveBound S J cauchy ν).1 else 0
        let βc_prev : AdditiveFastIndex S → ℝ := fun ν =>
          if ν < μ then (residualRecursiveBound S J cauchy ν).2 else 0
        have hβ_prev_nonneg : ∀ ν, 0 ≤ β_prev ν := fun ν => by
          dsimp [β_prev]
          by_cases hlt : ν < μ
          · rw [if_pos hlt]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
          · rw [if_neg hlt]
        have hβc_prev_nonneg : ∀ ν, 0 ≤ βc_prev ν := fun ν => by
          dsimp [βc_prev]
          by_cases hlt : ν < μ
          · rw [if_pos hlt]
            exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
          · rw [if_neg hlt]
        have hβ_mono : ∀ ν, β_prev ν ≤ β ν := by
          intro ν
          dsimp [β_prev, β]
          by_cases hlt : ν < μ
          · rw [if_pos hlt]
            have hleft_ν : residualLeftPart ν ≤ m := by
              have h1 : ν ≤ μ := hlt.le
              have h2 : residualLeftPart ν ≤ residualLeftPart μ := fun i => h1 (Fin.castAdd S.right.count i)
              exact fun i => (h2 i).trans ((hu μ hμ).1 i)
            have hdeg_ν : additiveFastDegree ν < L :=
              (additiveFastDegree_lt_of_lt hlt).trans_le (hu μ hμ).2
            have hcond : residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L := ⟨hleft_ν, hdeg_ν⟩
            rw [if_pos hcond]
          · rw [if_neg hlt]
            by_cases hcond : residualLeftPart ν ≤ m ∧ additiveFastDegree ν < L
            · rw [if_pos hcond]
              exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).1
            · rw [if_neg hcond]
        have hβc_mono : ∀ ν, βc_prev ν ≤ βc' ν := by
          intro ν
          dsimp [βc_prev, βc']
          by_cases hlt : ν < μ
          · rw [if_pos hlt]
            by_cases hmem : ν ∈ blockSndSupport S m
            · rw [if_pos hmem]
            · rw [if_neg hmem]
              have hleft_ν : residualLeftPart ν ≤ m := by
                have h1 : ν ≤ μ := hlt.le
                have h2 : residualLeftPart ν ≤ residualLeftPart μ := fun i => h1 (Fin.castAdd S.right.count i)
                exact fun i => (h2 i).trans ((hu μ hμ).1 i)
              rw [residualRecursiveBound_snd_of_not_mem_blockSndSupport S J cauchy m ν hleft_ν hmem]
          · rw [if_neg hlt]
            by_cases hmem : ν ∈ blockSndSupport S m
            · rw [if_pos hmem]
              exact (residualRecursiveBound_nonneg S J cauchy hJ hc ν).2
            · rw [if_neg hmem]
        have hmono := residual_majorants_mono S β_prev β βc_prev βc'
          hβ_prev_nonneg hβ_mono hβc_prev_nonneg hβc_mono μ L (hu μ hμ).2
        rw [residualRecursiveBound_eq S J cauchy μ]
        dsimp only
        change (∏ i, w i ^ μ i) * (if additiveImbalance S μ ≠ 0 then
            J μ * (residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ)
          else 0) ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))
        have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
          Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
        by_cases himbal : additiveImbalance S μ ≠ 0
        · rw [if_pos himbal]
          have hcauchy_le := hC₁' μ (hu μ hμ).1
          have hdrift_nonneg : 0 ≤ residualDriftMajorant S β_prev βc_prev μ := by
            dsimp [residualDriftMajorant]
            exact coeff_mul_nonneg _ _
              (fun a => realFastPolynomial_coeff_nonneg _ β_prev hβ_prev_nonneg a)
              (fun a => realFastPolynomial_coeff_nonneg _ βc_prev hβc_prev_nonneg a) _
          have hF_nonneg := residualCompositionMajorant_nonneg S β_prev hβ_prev_nonneg μ
          have hinside : residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ ≤
              CompPoly.coeff (f_idx μ) + C₁' * P_drift.coeff (f_idx μ) := by
            refine add_le_add hmono.1 ?_
            exact mul_le_mul hcauchy_le hmono.2 hdrift_nonneg hC₁'_nonneg
          calc (∏ i, w i ^ μ i) * (J μ * (residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ))
            _ = J μ * ((residualCompositionMajorant S β_prev μ + cauchy μ * residualDriftMajorant S β_prev βc_prev μ) * ∏ i, w i ^ μ i) := by ring
            _ ≤ J μ * ((CompPoly.coeff (f_idx μ) + C₁' * P_drift.coeff (f_idx μ)) * ∏ i, w i ^ μ i) := by
              refine mul_le_mul_of_nonneg_left ?_ (hJ μ)
              exact mul_le_mul_of_nonneg_right hinside hw_prod_nonneg
            _ = J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                  C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by ring
        · rw [if_neg himbal]
          have h_rhs_nonneg : 0 ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
            refine mul_nonneg (hJ μ) (add_nonneg ?_ ?_)
            · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
            · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
          calc (∏ i, w i ^ μ i) * 0 = 0 := mul_zero _
            _ ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                  C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := h_rhs_nonneg
      have hsplit1 : ∑ μ ∈ u, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 =
          (∑ μ ∈ u.filter (fun μ => residualLeftPart μ = 0), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) +
          (∑ μ ∈ u.filter (fun μ => ¬(residualLeftPart μ = 0)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) :=
        (Finset.sum_filter_add_sum_filter_not u (fun μ => residualLeftPart μ = 0) _).symm
      have hsplit2 : (∑ μ ∈ u.filter (fun μ => ¬(residualLeftPart μ = 0)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) =
          (∑ μ ∈ (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ∑ j, residualRightPart μ j < N), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) +
          (∑ μ ∈ (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ¬(∑ j, residualRightPart μ j < N)), (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) :=
        (Finset.sum_filter_add_sum_filter_not (u.filter (fun μ => ¬(residualLeftPart μ = 0))) (fun μ => ∑ j, residualRightPart μ j < N) _).symm
      let u_pure := u.filter (fun μ => residualLeftPart μ = 0)
      have hsum_pure : (∑ μ ∈ u_pure, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 2 := by
        have hterm_pure : ∀ μ ∈ u_pure, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 =
            y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy (Fin.append 0 (residualRightPart μ))).1 := by
          intro μ hμ
          rw [Finset.mem_filter] at hμ
          rw [blockWeights_prod_of_left_zero S e y μ hμ.2]
          have hμ_eq : μ = Fin.append 0 (residualRightPart μ) := by
            have h := append_residualParts S μ
            rw [hμ.2] at h
            exact h.symm
          exact congrArg (fun x => y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy x).1) hμ_eq
        rw [Finset.sum_congr rfl hterm_pure]
        have hinj_pure : Set.InjOn residualRightPart (↑u_pure : Set (AdditiveFastIndex S)) := by
          intro μ₁ h₁ μ₂ h₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          have h1 := append_residualParts S μ₁
          have h2 := append_residualParts S μ₂
          rw [h₁.2] at h1
          rw [h₂.2] at h2
          rw [← h1, ← h2, heq]
        have hsum_eq_pure := (Finset.sum_image (f := fun n => y ^ (∑ j, n j) *
            (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) hinj_pure).symm
        rw [hsum_eq_pure]
        have hle := pure_row_sum_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall (u_pure.image residualRightPart)
        have : 2 * C₀ * S.field.bound *
            ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤ Z / 2 := by
          dsimp [Z]
          rw [div_div]
          have hsmall' : 4 * (2 * C₀ * S.field.bound *
              ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)) ≤
              S.stateRadius / residualCauchyConstant S := by
            calc 4 * (2 * C₀ * S.field.bound *
                ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1))
              _ = 8 * C₀ * S.field.bound *
                  ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by ring
              _ ≤ S.stateRadius / residualCauchyConstant S := hsmall
          calc 2 * C₀ * S.field.bound *
              ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1)
            _ ≤ (S.stateRadius / residualCauchyConstant S) / 4 := by linarith
            _ = S.stateRadius / (residualCauchyConstant S * 4) := by ring
            _ = S.stateRadius / (2 * residualCauchyConstant S * 2) := by ring
        exact hle.trans this
      let u₀ := (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ∑ j, residualRightPart μ j < N)
      have hsum_0 : (∑ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 8 := by
        have hu₀_sub : u₀ ⊆ blockInitialSet S m N := by
          intro μ hμ
          rw [Finset.mem_filter, Finset.mem_filter] at hμ
          have hleft := (hu μ hμ.1.1).1
          exact mem_blockInitialSet_of_conditions S m N μ hleft hμ.1.2 hμ.2
        have hterm_u₀ : ∀ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
            e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) := by
          intro μ hμ
          have hmem := hu₀_sub hμ
          have hpos := sum_residualLeftPart_pos_of_mem_blockInitialSet S m N μ hmem
          have hw_le := blockWeights_prod_le_mul_y S e y he_pos.le he_le_one hy.le μ hpos
          have h1_nonneg := (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1
          calc (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1
            _ ≤ (e * y ^ (∑ j, residualRightPart μ j)) * (residualRecursiveBound S J cauchy μ).1 :=
              mul_le_mul_of_nonneg_right hw_le h1_nonneg
            _ = e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) := by ring
        have hsum_le_u₀ : (∑ μ ∈ u₀, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤
            ∑ μ ∈ u₀, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) :=
          Finset.sum_le_sum hterm_u₀
        have hnonneg_term_u₀ : ∀ μ, 0 ≤ e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) := fun μ =>
          mul_nonneg he_pos.le (mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc μ).1)
        have hsum_sub : (∑ μ ∈ u₀, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1)) ≤
            ∑ μ ∈ blockInitialSet S m N, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu₀_sub (fun μ _ _ => hnonneg_term_u₀ μ)
        have hsum_mul : (∑ μ ∈ blockInitialSet S m N, e * (y ^ (∑ j, residualRightPart μ j) * (residualRecursiveBound S J cauchy μ).1)) =
            e * K₀ := by
          dsimp [K₀]
          rw [← Finset.mul_sum]
        exact hsum_le_u₀.trans (hsum_sub.trans (hsum_mul.trans_le he_mul))
      let u_tail := (u.filter (fun μ => ¬(residualLeftPart μ = 0))).filter (fun μ => ¬(∑ j, residualRightPart μ j < N))
      have hsum_tail : (∑ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤ Z / 8 := by
        have hterm_tail : ∀ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1 ≤
            ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := by
          intro μ hμ
          have hμ_u : μ ∈ u := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
          have hle_term := hterm_le μ hμ_u
          have hJ_le : J μ ≤ ε := by
            have hleft := (hu μ hμ_u).1
            have hright_ge : N ≤ ∑ j, residualRightPart μ j := by
              have := (Finset.mem_filter.mp hμ).2
              omega
            exact hN μ hleft hright_ge
          have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
          have hinside_nonneg : 0 ≤ CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) := by
            refine add_nonneg ?_ ?_
            · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
            · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
          calc (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1
            _ ≤ J μ * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := hle_term
            _ ≤ ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
                C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
              mul_le_mul_of_nonneg_right hJ_le hinside_nonneg
        have hsum_le_tail : (∑ μ ∈ u_tail, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) ≤
            ∑ μ ∈ u_tail, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
          Finset.sum_le_sum hterm_tail
        have hsub_tail : u_tail ⊆ u := fun μ hμ => (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).1
        have hnonneg_tail : ∀ μ, 0 ≤ ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) := fun μ => by
          have hw_prod_nonneg : 0 ≤ ∏ i, w i ^ μ i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (hw_nonneg i) _
          refine mul_nonneg hε_pos.le (add_nonneg ?_ ?_)
          · exact mul_nonneg (compPoly_coeff_nonneg S L β hβ_nonneg _) hw_prod_nonneg
          · exact mul_nonneg hC₁'_nonneg (mul_nonneg (hdrift_coeff_nonneg _) hw_prod_nonneg)
        have hsum_sub_tail : (∑ μ ∈ u_tail, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))) ≤
            ∑ μ ∈ u, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
              C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_tail (fun μ _ _ => hnonneg_tail μ)
        have hsum_distrib : (∑ μ ∈ u, ε * (CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i) +
            C₁' * (P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)))) =
            ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
            (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) := by
          rw [← Finset.mul_sum]
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          ring
        have hle_tail_const : ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
            (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤
            ε * M_tail := by
          have h1 : ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤ ε * M_comp :=
            mul_le_mul_of_nonneg_left hcomp_sum hε_pos.le
          have h2 : (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i)) ≤
              (ε * C₁') * (Z * (e * M_snd)) :=
            mul_le_mul_of_nonneg_left hdrift_sum (mul_nonneg hε_pos.le hC₁'_nonneg)
          have h3 : (ε * C₁') * (Z * (e * M_snd)) ≤ ε * (C₁' * Z * y * M_snd) := by
            have h_mid : (ε * C₁') * (Z * (e * M_snd)) = (ε * C₁' * Z * M_snd) * e := by ring
            have h_goal : ε * (C₁' * Z * y * M_snd) = (ε * C₁' * Z * M_snd) * y := by ring
            rw [h_mid, h_goal]
            have h_coeff : 0 ≤ ε * C₁' * Z * M_snd :=
              mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le hC₁'_nonneg) hZ_nonneg) hM_snd_nonneg
            exact mul_le_mul_of_nonneg_left he_le_y h_coeff
          calc ε * (∑ μ ∈ u, CompPoly.coeff (f_idx μ) * (∏ i, w i ^ μ i)) +
              (ε * C₁') * (∑ μ ∈ u, P_drift.coeff (f_idx μ) * (∏ i, w i ^ μ i))
            _ ≤ ε * M_comp + (ε * C₁') * (Z * (e * M_snd)) := add_le_add h1 h2
            _ ≤ ε * M_comp + ε * (C₁' * Z * y * M_snd) := add_le_add le_rfl h3
            _ = ε * M_tail := by dsimp [M_tail]; ring
        exact hsum_le_tail.trans (hsum_sub_tail.trans (hsum_distrib.trans_le (hle_tail_const.trans hε_mul)))
      rw [hsplit1, hsplit2]
      change (∑ μ ∈ u_pure, _) + ((∑ μ ∈ u₀, _) + (∑ μ ∈ u_tail, _)) ≤ Z
      linarith [hsum_pure, hsum_0, hsum_tail]
  have hnonneg_term : ∀ n : Fin S.right.count → ℕ,
      0 ≤ y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 := fun n =>
    mul_nonneg (pow_nonneg hy.le _) (residualRecursiveBound_nonneg S J cauchy hJ hc _).1
  have hbound : ∀ u : Finset (Fin S.right.count → ℕ),
      ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 ≤
        Z / e ^ (∑ i, m i) := by
    intro u
    let u_idx := u.image (fun n => Fin.append m n)
    let L := (∑ i, m i) + ∑ n ∈ u, ∑ j, n j
    have hu_deg : ∀ μ ∈ u_idx, residualLeftPart μ ≤ m ∧ additiveFastDegree μ ≤ L := by
      intro μ hμ
      rw [Finset.mem_image] at hμ
      rcases hμ with ⟨n, hn, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · dsimp [residualLeftPart]
        rw [Fin.append_left]
      · dsimp [additiveFastDegree, L]
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin S.left.count, Fin.append m n (Fin.castAdd S.right.count i) = ∑ i, m i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.append_left]
        have h2 : ∑ j : Fin S.right.count, Fin.append m n (Fin.natAdd S.left.count j) = ∑ j, n j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.append_right]
        rw [h1, h2]
        have : ∑ j, n j ≤ ∑ n' ∈ u, ∑ j, n' j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn
        omega
    have hsum_le := hdeg L u_idx hu_deg
    have hinj_app : Set.InjOn (fun n => Fin.append m n) (↑u : Set (Fin S.right.count → ℕ)) := by
      intro n₁ _ n₂ _ heq
      dsimp at heq
      ext j
      have := congrFun heq (Fin.natAdd S.left.count j)
      rw [Fin.append_right, Fin.append_right] at this
      exact this
    have hterm_app : (∑ μ ∈ u_idx, (∏ i, w i ^ μ i) * (residualRecursiveBound S J cauchy μ).1) =
        ∑ n ∈ u, (∏ i, w i ^ (Fin.append m n i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
      Finset.sum_image hinj_app
    rw [hterm_app] at hsum_le
    have hprod_app : ∀ n ∈ u, ∏ i, w i ^ (Fin.append m n i) = e ^ (∑ i, m i) * y ^ (∑ j, n j) := fun n _ =>
      blockWeights_prod_append S e y m n
    have hcongr_prod : (∑ n ∈ u, (∏ i, w i ^ (Fin.append m n i)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) =
        ∑ n ∈ u, (e ^ (∑ i, m i) * y ^ (∑ j, n j)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 :=
      Finset.sum_congr rfl (fun n hn => by rw [hprod_app n hn])
    rw [hcongr_prod] at hsum_le
    have hfactor : (∑ n ∈ u, (e ^ (∑ i, m i) * y ^ (∑ j, n j)) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) =
        e ^ (∑ i, m i) * ∑ n ∈ u, y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1 := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    rw [hfactor] at hsum_le
    have he_pow_pos : 0 < e ^ (∑ i, m i) := pow_pos he_pos _
    rw [mul_comm] at hsum_le
    exact (le_div_iff₀ he_pow_pos).mpr hsum_le
  exact summable_of_sum_le hnonneg_term hbound

/-- For each fixed left index the right sums of the recursive majorant converge on one fast
radius `y`, which depends only on the field's constants and on a uniform kernel bound `C₀` of
the pure row; the pure-row sum is small. Source: `06-additive.tex:357–415`. -/
theorem residual_row_sums (S : AdditiveBSpec) (J cauchy : AdditiveFastIndex S → ℝ)
    (hJ : ∀ μ, 0 ≤ J μ) (hc : ∀ μ, 0 ≤ cauchy μ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hJpure : ∀ μ, residualLeftPart μ = 0 → J μ ≤ C₀)
    (hJrow : ∀ (m : Fin S.left.count → ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ μ,
      residualLeftPart μ ≤ m → N ≤ ∑ j, residualRightPart μ j → J μ ≤ ε)
    (hcrow : ∀ m : Fin S.left.count → ℕ, ∃ C : ℝ, ∀ μ, residualLeftPart μ ≤ m → cauchy μ ≤ C)
    (y : ℝ) (hy : 0 < y) (hyc : 2 * residualCauchyConstant S * y ≤ S.profileRadius)
    (hsmall : 8 * C₀ * S.field.bound *
      ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) ≤
        S.stateRadius / residualCauchyConstant S) :
    (∀ m : Fin S.left.count → ℕ,
      Summable (fun n : Fin S.right.count → ℕ =>
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).1) ∧
      Summable (fun n : Fin S.right.count → ℕ =>
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append m n)).2)) ∧
    (∑' n : Fin S.right.count → ℕ,
        y ^ (∑ j, n j) * (residualRecursiveBound S J cauchy (Fin.append 0 n)).1) ≤
      2 * C₀ * S.field.bound *
        ((1 - residualCauchyConstant S * y / S.profileRadius)⁻¹ ^ S.right.count - 1) := by
  refine ⟨fun m => ⟨?_, summable_snd_row S J cauchy y m⟩, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      exact (pure_row_summable_and_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall).1
    · exact block_row_summable S J cauchy hJ hc C₀ hC₀ hJpure hJrow hcrow y hy hyc hsmall m
  · exact (pure_row_summable_and_le S J cauchy hJ hc C₀ hC₀ hJpure y hy hyc hsmall).2

end Hilbert16.AdditiveB
