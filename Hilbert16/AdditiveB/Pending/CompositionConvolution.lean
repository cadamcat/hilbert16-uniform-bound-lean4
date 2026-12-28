import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.MajorantEvalSum
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.PrimitiveModels
/-! # The linear composition majorant is a convolution with a convergent kernel -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem summable_geometric_fastIndex {n : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun μ : Fin n → ℕ => r ^ (∑ i, μ i)) := by
  classical
  induction n with
  | zero =>
      exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      let f : (Fin (n + 1) → ℕ) → ℝ := fun μ => r ^ (∑ i, μ i)
      let g : ℕ × (Fin n → ℕ) → ℝ := fun p => r ^ (p.1 + ∑ i, p.2 i)
      have heq : f ∘ e = g := by
        funext p
        simp [f, g, e, Fin.sum_univ_succ]
      have hpair : Summable g := by
        apply (summable_prod_of_nonneg (fun p : ℕ × (Fin n → ℕ) =>
          pow_nonneg hr0 (p.1 + ∑ i, p.2 i))).2
        constructor
        · intro k
          have hk : (fun μ : Fin n → ℕ => r ^ (k + ∑ i, μ i)) =
              fun μ => r ^ k * r ^ (∑ i, μ i) := by
            funext μ
            rw [pow_add]
          rw [hk]
          exact ih.mul_left _
        · have hgeom : Summable (fun k : ℕ => r ^ k) :=
            summable_geometric_of_lt_one hr0 hr1
          have hout : Summable (fun k : ℕ =>
              ∑' μ : Fin n → ℕ, r ^ (k + ∑ i, μ i)) := by
            have hts : ∀ k, (∑' μ : Fin n → ℕ, r ^ (k + ∑ i, μ i)) =
                r ^ k * ∑' μ : Fin n → ℕ, r ^ (∑ i, μ i) := by
              intro k
              rw [show (fun μ : Fin n → ℕ => r ^ (k + ∑ i, μ i)) =
                  fun μ => r ^ k * r ^ (∑ i, μ i) by
                funext μ
                rw [pow_add]]
              rw [tsum_mul_left]
            convert hgeom.mul_right (∑' μ : Fin n → ℕ, r ^ (∑ i, μ i)) using 1
            ext k
            exact hts k
          simpa [g] using hout
      have hcomp : Summable (f ∘ e) := by rw [heq]; exact hpair
      exact (e.summable_iff (f := f)).1 hcomp

private lemma geom_sum_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 2 := by
  have hlt : r < 1 := lt_of_le_of_lt hr1 (by norm_num)
  have h := (summable_geometric_of_lt_one hr0 hlt).sum_le_tsum (Finset.range N)
    (fun k _ => pow_nonneg hr0 k)
  rw [tsum_geometric_of_lt_one hr0 hlt] at h
  have hinv : (1 - r)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by linarith) (by norm_num)).2 (by linarith)
  have hinv' : (1 - r)⁻¹ ≤ 2 := by simpa using hinv
  exact h.trans hinv'

private theorem realFastPolynomial_coeff {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ)
    (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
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

private theorem eval_realFastPolynomial_le_tsum {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (r : ℝ) (hr : 0 ≤ r) (hc : ∀ ν, 0 ≤ c ν)
    (hs : Summable fun ν => c ν * r ^ (∑ i, ν i)) :
    MvPolynomial.eval (fun _ : Fin n => r) (realFastPolynomial N c) ≤
      ∑' ν, c ν * r ^ (∑ i, ν i) := by
  classical
  let f : (Fin n → ℕ) → ℝ := fun ν => c ν * r ^ (∑ i, ν i)
  let e : (Fin n → Fin (N + 1)) → (Fin n → ℕ) := fun μ i => (μ i).val
  let I : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  have heval : MvPolynomial.eval (fun _ : Fin n => r) (realFastPolynomial N c) =
      ∑ μ ∈ I, f (e μ) := by
    simp only [realFastPolynomial, MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl ?_
    intro μ hμ
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    have hp : (∏ i : Fin n, r ^ (μ i).val) = r ^ (∑ i : Fin n, (μ i).val) := by
      simpa using (Finset.prod_pow_eq_pow_sum (s := Finset.univ)
        (f := fun i : Fin n => (μ i).val) r)
    rw [hp]
  have hinj : Set.InjOn e (↑I : Set (Fin n → Fin (N + 1))) := by
    intro a _ b _ h
    funext i
    exact Fin.ext (congrFun h i)
  have hsum : (∑ μ ∈ I, f (e μ)) = ∑ ν ∈ I.image e, f ν := by
    symm
    exact Finset.sum_image hinj
  calc
    MvPolynomial.eval (fun _ : Fin n => r) (realFastPolynomial N c)
        = ∑ μ ∈ I, f (e μ) := heval
    _ = ∑ ν ∈ I.image e, f ν := hsum
    _ ≤ ∑' ν, f ν := hs.sum_le_tsum (I.image e)
      (fun ν _ => mul_nonneg (hc ν) (pow_nonneg hr _))

private theorem eval_substituted_pderiv_eq_sum {n N : ℕ}
    (F : (Fin (n + 1) → ℕ) → ℝ) (β : (Fin n → ℕ) → ℝ) (ρ : ℝ) :
    let T := realFastPolynomial N β
    let z := MvPolynomial.eval (fun _ : Fin n => ρ) T
    MvPolynomial.eval (fun _ : Fin n => ρ)
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
        (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))) =
      ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        F (fun i => (μ i).val) * ((μ (Fin.last n)).val : ℝ) *
          ρ ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
          z ^ ((μ (Fin.last n)).val - 1) := by
  classical
  dsimp
  let T := realFastPolynomial N β
  let z := MvPolynomial.eval (fun _ : Fin n => ρ) T
  let w : Fin (n + 1) → ℝ := fun i =>
    if h : i.val < n then ρ else z
  have hwfast (j : Fin n) : w (Fin.castSucc j) = ρ := by
    simp [w, Fin.val_castSucc, j.isLt]
  have hwlast : w (Fin.last n) = z := by
    simp [w, Fin.val_last]
  have hcomp :
      MvPolynomial.eval (fun _ : Fin n => ρ)
          (MvPolynomial.eval₂Hom MvPolynomial.C
            (fun i : Fin (n + 1) =>
              if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
            (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))) =
        MvPolynomial.eval w (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F)) := by
    change MvPolynomial.eval (fun _ : Fin n => ρ)
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun i : Fin (n + 1) =>
            if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
          (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))) = _
    rw [MvPolynomial.eval_eval₂]
    have hC : (MvPolynomial.eval (fun _ : Fin n => ρ)).comp MvPolynomial.C =
        RingHom.id ℝ := by
      ext x
      simp
    rw [hC]
    have hw : (fun i : Fin (n + 1) =>
        MvPolynomial.eval (fun _ : Fin n => ρ)
          (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)) = w := by
      funext i
      by_cases hi : i.val < n
      · simp [w, hi, MvPolynomial.eval_X]
      · simp [w, hi, T, z]
    rw [hw, MvPolynomial.eval₂_id]
  have hterm (μ : Fin (n + 1) → Fin (N + 1)) :
      MvPolynomial.eval w
          (MvPolynomial.pderiv (Fin.last n)
            (MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
              (F (fun i => (μ i).val)))) =
        F (fun i => (μ i).val) * ((μ (Fin.last n)).val : ℝ) *
          ρ ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) *
          z ^ ((μ (Fin.last n)).val - 1) := by
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial, Finsupp.prod_pow]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Fin.prod_univ_castSucc]
    have hfastExponent (j : Fin n) :
        (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) -
          Finsupp.single (Fin.last n) (1 : ℕ)) (Fin.castSucc j) =
        (μ (Fin.castSucc j)).val := by
      rw [Finsupp.tsub_apply]
      simp [Finsupp.equivFunOnFinite]
    have hlastExponent :
        (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) -
          Finsupp.single (Fin.last n) (1 : ℕ)) (Fin.last n) =
        (μ (Fin.last n)).val - 1 := by
      rw [Finsupp.tsub_apply]
      simp [Finsupp.equivFunOnFinite]
    simp_rw [hfastExponent, hlastExponent, hwfast, hwlast]
    have hp : (∏ j : Fin n, ρ ^ (μ (Fin.castSucc j)).val) =
        ρ ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) := by
      simpa using (Finset.prod_pow_eq_pow_sum (s := Finset.univ)
        (f := fun j : Fin n => (μ (Fin.castSucc j)).val) ρ)
    rw [hp]
    ring
  have hcomp' :
      MvPolynomial.eval (fun _ : Fin n => ρ)
          (MvPolynomial.eval₂ MvPolynomial.C
            (fun i : Fin (n + 1) =>
              if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
            (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))) =
        MvPolynomial.eval w (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F)) := by
    simpa only [MvPolynomial.coe_eval₂Hom] using hcomp
  rw [hcomp', realFastPolynomial, map_sum, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl ?_
  intro μ hμ
  exact hterm μ

private lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        k + 1 + 1 ≤ 2 * (k + 1) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma weighted_geom_sum_le_eight {N : ℕ} {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ 1 / 4) :
    ∑ e : Fin (N + 1), (e.val : ℝ) * z ^ (e.val - 1) ≤ 8 := by
  have hterm (e : Fin (N + 1)) :
      (e.val : ℝ) * z ^ (e.val - 1) ≤ 4 * (1 / 2 : ℝ) ^ e.val := by
    by_cases he : e.val = 0
    · simp [he]
    have hpos : 0 < e.val := Nat.pos_of_ne_zero he
    have hecast : (e.val : ℝ) ≤ (2 : ℝ) ^ e.val := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ e.val) (nat_succ_le_two_pow e.val))
    have hzpow : z ^ (e.val - 1) ≤ (1 / 4 : ℝ) ^ (e.val - 1) :=
      pow_le_pow_left₀ hz0 hz (e.val - 1)
    have hpow : (1 / 4 : ℝ) ^ (e.val - 1) = 4 * (1 / 4 : ℝ) ^ e.val := by
      have heq : e.val - 1 + 1 = e.val := Nat.sub_add_cancel hpos
      calc
        (1 / 4 : ℝ) ^ (e.val - 1) =
            4 * ((1 / 4 : ℝ) ^ (e.val - 1) * (1 / 4)) := by ring
        _ = 4 * (1 / 4 : ℝ) ^ e.val := by rw [← pow_succ, heq]
    calc
      (e.val : ℝ) * z ^ (e.val - 1)
          ≤ (2 : ℝ) ^ e.val * (1 / 4 : ℝ) ^ (e.val - 1) :=
            mul_le_mul hecast hzpow (pow_nonneg hz0 _) (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ e.val := by
            rw [hpow]
            calc
              (2 : ℝ) ^ e.val * (4 * (1 / 4 : ℝ) ^ e.val) =
                  4 * ((2 : ℝ) ^ e.val * (1 / 4 : ℝ) ^ e.val) := by ring
              _ = 4 * ((2 : ℝ) * (1 / 4)) ^ e.val := by rw [← mul_pow]
              _ = 4 * (1 / 2 : ℝ) ^ e.val := by norm_num
  have hsum :
      ∑ e : Fin (N + 1), 4 * (1 / 2 : ℝ) ^ e.val ≤ 8 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 4 * (1 / 2 : ℝ) ^ k) (N + 1)]
    calc
      (∑ k ∈ Finset.range (N + 1), 4 * (1 / 2 : ℝ) ^ k) =
          4 * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
            rw [← Finset.mul_sum]
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left
          (geom_sum_le_two (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (N + 1))
          (by norm_num)
      _ = 8 := by norm_num
  calc
    ∑ e : Fin (N + 1), (e.val : ℝ) * z ^ (e.val - 1)
        ≤ ∑ e : Fin (N + 1), 4 * (1 / 2 : ℝ) ^ e.val :=
          Finset.sum_le_sum fun e _ => hterm e
    _ ≤ 8 := hsum

private lemma geometric_fast_box_le_two_pow {n N : ℕ} :
    ∑ μ : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (μ j).val ≤ 2 ^ n := by
  let g : Fin n → ℝ := fun j => ∑ e : Fin (N + 1), (1 / 2 : ℝ) ^ e.val
  have hfactor :
      (∑ μ : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (μ j).val) = ∏ j, g j := by
    simpa [g, Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin (N + 1))) )
        (fun j (e : Fin (N + 1)) => (1 / 2 : ℝ) ^ e.val)).symm
  have hg : ∀ j, g j ≤ 2 := by
    intro j
    dsimp [g]
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) (N + 1)]
    exact geom_sum_le_two (by norm_num) (by norm_num) (N + 1)
  rw [hfactor]
  calc
    ∏ j, g j ≤ ∏ _j : Fin n, (2 : ℝ) :=
      Finset.prod_le_prod₀ (fun j _ => (by positivity : 0 ≤ g j)) (fun j _ => hg j)
    _ = 2 ^ n := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem eval_substituted_pderiv_le {n N : ℕ}
    (F : (Fin (n + 1) → ℕ) → ℝ) (β : (Fin n → ℕ) → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν)
    (B A Cv ρ : ℝ)
    (hFgeo : ∀ α, F α ≤ B * A ^ (∑ j, α (Fin.castSucc j)) *
      Cv ^ α (Fin.last n))
    (hB : 0 ≤ B) (hA : |A| * ρ ≤ 1 / 2) (hρ : 0 ≤ ρ)
    (hCvZ : |Cv| * MvPolynomial.eval (fun _ : Fin n => ρ)
      (realFastPolynomial N β) ≤ 1 / 4) :
    MvPolynomial.eval (fun _ : Fin n => ρ)
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
          else realFastPolynomial N β)
        (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))) ≤
      B * |Cv| * 8 * 2 ^ n := by
  classical
  let T := realFastPolynomial N β
  let z := MvPolynomial.eval (fun _ : Fin n => ρ) T
  let e := fun μ : Fin (n + 1) → Fin (N + 1) => (μ (Fin.last n)).val
  let I : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let U : (Fin (n + 1) → Fin (N + 1)) → ℝ := fun μ =>
    B * |Cv| * (∏ j : Fin n, (1 / 2 : ℝ) ^ (μ (Fin.castSucc j)).val) *
      (e μ : ℝ) * (1 / 4 : ℝ) ^ (e μ - 1)
  have hz0 : 0 ≤ z := by
    dsimp [z, T]
    rw [realFastPolynomial, MvPolynomial.eval_sum]
    apply Finset.sum_nonneg
    intro μ hμ
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
    exact mul_nonneg (hβ (fun i => (μ i).val))
      (Finset.prod_nonneg fun _ _ => pow_nonneg hρ _)
  have hterm : ∀ μ ∈ I,
      F (fun i => (μ i).val) * (e μ : ℝ) *
        ρ ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) * z ^ (e μ - 1) ≤ U μ := by
    intro μ hμ
    let α : Fin (n + 1) → ℕ := fun i => (μ i).val
    let d : ℕ := ∑ j : Fin n, α (Fin.castSucc j)
    let k : ℕ := α (Fin.last n)
    by_cases hk : k = 0
    · simp [U, e, α, k, hk]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hdA : α (Fin.last n) = k := rfl
    have hFast : (∑ j : Fin n, α (Fin.castSucc j)) = d := rfl
    have hFabs : F α ≤ B * |A| ^ d * |Cv| ^ k := by
      calc
        F α ≤ B * A ^ (∑ j, α (Fin.castSucc j)) * Cv ^ α (Fin.last n) := hFgeo α
        _ ≤ |(B * A ^ d) * Cv ^ k| := le_abs_self _
        _ = B * |A| ^ d * |Cv| ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_pow, abs_pow]
    have hscale : |A| ^ d * ρ ^ d =
        ∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j) := by
      have hprod :
          (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) =
            (|A| * ρ) ^ d := by
        simpa [d] using (Finset.prod_pow_eq_pow_sum (s := Finset.univ)
          (f := fun j : Fin n => α (Fin.castSucc j)) (|A| * ρ))
      calc
        |A| ^ d * ρ ^ d = (|A| * ρ) ^ d := by rw [← mul_pow]
        _ = ∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j) := hprod.symm
    have hfastprod :
        (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) ≤
          ∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j) :=
      Finset.prod_le_prod₀
        (fun j _ => pow_nonneg (mul_nonneg (abs_nonneg A) hρ) _)
        (fun j _ => pow_le_pow_left₀ (mul_nonneg (abs_nonneg A) hρ) hA _)
    have hcvFactor : |Cv| ^ k * z ^ (k - 1) = |Cv| * (|Cv| * z) ^ (k - 1) := by
      have hkEq : k = (k - 1) + 1 := by omega
      have hzexp : (k - 1 + 1) - 1 = k - 1 := by omega
      calc
        |Cv| ^ k * z ^ (k - 1) =
            (|Cv| ^ (k - 1) * |Cv|) * z ^ (k - 1) := by
              rw [hkEq, pow_succ, hzexp]
        _ = |Cv| * (|Cv| * z) ^ (k - 1) := by
              rw [mul_pow]
              ring
    have hstatepow : (k : ℝ) * (|Cv| * z) ^ (k - 1) ≤
        (k : ℝ) * (1 / 4 : ℝ) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (abs_nonneg Cv) hz0) hCvZ _) (Nat.cast_nonneg k)
    have hfactored :
        F α * (k : ℝ) * ρ ^ d * z ^ (k - 1) ≤
          B * |Cv| * (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
            (k : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
      have hbase :
          F α * (k : ℝ) * ρ ^ d * z ^ (k - 1) ≤
            (B * |A| ^ d * |Cv| ^ k) * (k : ℝ) * ρ ^ d * z ^ (k - 1) := by
        calc
          F α * (k : ℝ) * ρ ^ d * z ^ (k - 1) =
              F α * ((k : ℝ) * ρ ^ d * z ^ (k - 1)) := by ring
          _ ≤ (B * |A| ^ d * |Cv| ^ k) * ((k : ℝ) * ρ ^ d * z ^ (k - 1)) :=
              mul_le_mul_of_nonneg_right hFabs (by positivity)
          _ = (B * |A| ^ d * |Cv| ^ k) * (k : ℝ) * ρ ^ d * z ^ (k - 1) := by ring
      have hfactor :
          (B * |A| ^ d * |Cv| ^ k) * (k : ℝ) * ρ ^ d * z ^ (k - 1) =
            B * (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) *
              ((k : ℝ) * (|Cv| ^ k * z ^ (k - 1))) := by
        calc
          (B * |A| ^ d * |Cv| ^ k) * (k : ℝ) * ρ ^ d * z ^ (k - 1) =
              B * (|A| ^ d * ρ ^ d) *
                ((k : ℝ) * (|Cv| ^ k * z ^ (k - 1))) := by ring
          _ = B * (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) *
                ((k : ℝ) * (|Cv| ^ k * z ^ (k - 1))) := by rw [hscale]
      calc
        F α * (k : ℝ) * ρ ^ d * z ^ (k - 1)
            ≤ (B * |A| ^ d * |Cv| ^ k) * (k : ℝ) * ρ ^ d * z ^ (k - 1) := hbase
        _ = B *
              (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) *
              ((k : ℝ) * (|Cv| ^ k * z ^ (k - 1))) := hfactor
        _ = B *
              (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) *
              ((k : ℝ) * (|Cv| * (|Cv| * z) ^ (k - 1))) := by rw [hcvFactor]
        _ = (B * |Cv|) *
              (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) *
              ((k : ℝ) * (|Cv| * z) ^ (k - 1)) := by ring
        _ ≤ (B * |Cv|) *
              (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
              ((k : ℝ) * (1 / 4 : ℝ) ^ (k - 1)) := by
          calc
            (B * |Cv|) *
                (∏ j : Fin n, (|A| * ρ) ^ α (Fin.castSucc j)) *
                ((k : ℝ) * (|Cv| * z) ^ (k - 1))
                ≤ (B * |Cv|) *
                    (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
                    ((k : ℝ) * (|Cv| * z) ^ (k - 1)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hfastprod
                      (mul_nonneg hB (abs_nonneg Cv))) (by positivity)
            _ ≤ (B * |Cv|) *
                  (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
                  ((k : ℝ) * (1 / 4 : ℝ) ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left hstatepow (by positivity)
            _ = (B * |Cv|) *
                  (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
                  (k : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by ring
            _ = B * |Cv| *
                  (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
                  (k : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by ring
            _ = (B * |Cv|) *
                  (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
                  ((k : ℝ) * (1 / 4 : ℝ) ^ (k - 1)) := by ring
        _ = B * |Cv| *
              (∏ j : Fin n, (1 / 2 : ℝ) ^ α (Fin.castSucc j)) *
              (k : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by ring
    simpa [U, e, α, d, k] using hfactored
  have hbox : ∑ μ : Fin (n + 1) → Fin (N + 1), U μ =
      B * |Cv| *
        (∑ a : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (a j).val) *
        (∑ k : Fin (N + 1), (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1)) := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin (N + 1))) U]
    have hsnoc (p : Fin (N + 1) × (Fin n → Fin (N + 1))) :
        Fin.snocEquiv (fun _ : Fin (n + 1) => Fin (N + 1)) p = Fin.snoc p.2 p.1 := by
      funext i
      rfl
    simp_rw [hsnoc, Fintype.sum_prod_type]
    have hterm' (k : Fin (N + 1)) (a : Fin n → Fin (N + 1)) :
        U (Fin.snoc a k) =
          B * |Cv| * (∏ j, (1 / 2 : ℝ) ^ (a j).val) *
            (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1) := by
      simp [U, e, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hterm']
    have hinner (k : Fin (N + 1)) :
        (∑ a : Fin n → Fin (N + 1),
          B * |Cv| * (∏ j, (1 / 2 : ℝ) ^ (a j).val) *
            (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1)) =
          B * |Cv| * (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1) *
            ∑ a : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (a j).val := by
      calc
        (∑ a : Fin n → Fin (N + 1),
          B * |Cv| * (∏ j, (1 / 2 : ℝ) ^ (a j).val) *
            (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1)) =
          ∑ a : Fin n → Fin (N + 1),
            (B * |Cv| * (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1)) *
              ∏ j, (1 / 2 : ℝ) ^ (a j).val := by
                apply Finset.sum_congr rfl
                intro a ha
                ring
        _ = B * |Cv| * (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1) *
              ∑ a : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (a j).val :=
            (Finset.mul_sum _ _ _).symm
    simp_rw [hinner]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hboxBound :
      ∑ μ : Fin (n + 1) → Fin (N + 1), U μ ≤ B * |Cv| * 8 * 2 ^ n := by
    rw [hbox]
    have hfast := geometric_fast_box_le_two_pow (n := n) (N := N)
    have hstate := weighted_geom_sum_le_eight (N := N) (z := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)
    have hpref : 0 ≤ B * |Cv| := mul_nonneg hB (abs_nonneg Cv)
    calc
      B * |Cv| *
          (∑ a : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (a j).val) *
          (∑ k : Fin (N + 1), (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1))
          ≤ B * |Cv| * 2 ^ n * 8 := by
            calc
              B * |Cv| *
                    (∑ a : Fin n → Fin (N + 1), ∏ j, (1 / 2 : ℝ) ^ (a j).val) *
                    (∑ k : Fin (N + 1), (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1))
                  ≤ B * |Cv| * 2 ^ n *
                      (∑ k : Fin (N + 1), (k.val : ℝ) * (1 / 4 : ℝ) ^ (k.val - 1)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hfast hpref) (by positivity)
              _ ≤ B * |Cv| * 2 ^ n * 8 :=
                    mul_le_mul_of_nonneg_left hstate (by positivity)
              _ = B * |Cv| * 2 ^ n * 8 := by ring
          _ = B * |Cv| * 8 * 2 ^ n := by ring
  have hsource :
      MvPolynomial.eval (fun _ : Fin n => ρ)
          (MvPolynomial.eval₂Hom MvPolynomial.C
            (fun i : Fin (n + 1) =>
              if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
            (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))) =
        ∑ μ ∈ I,
          F (fun i => (μ i).val) * (e μ : ℝ) *
            ρ ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) * z ^ (e μ - 1) := by
    exact eval_substituted_pderiv_eq_sum F β ρ
  calc
    MvPolynomial.eval (fun _ : Fin n => ρ)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) =>
            if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
          (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F)))
        = ∑ μ ∈ I,
            F (fun i => (μ i).val) * (e μ : ℝ) *
              ρ ^ (∑ j : Fin n, (μ (Fin.castSucc j)).val) * z ^ (e μ - 1) := hsource
    _ ≤ ∑ μ ∈ I, U μ := Finset.sum_le_sum fun μ hμ => hterm μ hμ
    _ ≤ ∑ μ : Fin (n + 1) → Fin (N + 1), U μ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun μ _ _ => by
          dsimp [U, e]
          positivity)
    _ ≤ B * |Cv| * 8 * 2 ^ n := hboxBound

private theorem coeff_nonneg_mul {σ : Type*} [DecidableEq σ]
    (P Q : MvPolynomial σ ℝ) (hP : ∀ m, 0 ≤ P.coeff m)
    (hQ : ∀ m, 0 ≤ Q.coeff m) (m : σ →₀ ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (hP d.1) (hQ d.2)

private theorem coeff_nonneg_pow {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m) :
    ∀ k m, 0 ≤ (P ^ k).coeff m := by
  intro k
  induction k with
  | zero =>
      intro m
      simp only [pow_zero, MvPolynomial.coeff_one]
      split <;> simp
  | succ k ih =>
      intro m
      rw [pow_succ]
      exact coeff_nonneg_mul (P ^ k) P ih hP m

private theorem coeff_nonneg_prod {σ ι : Type*} [DecidableEq σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℝ)
    (hP : ∀ i ∈ s, ∀ m, 0 ≤ (P i).coeff m) (m : σ →₀ ℕ) :
    0 ≤ (∏ i ∈ s, P i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
      simp only [Finset.prod_empty, MvPolynomial.coeff_one]
      split <;> simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact coeff_nonneg_mul (P i) (∏ j ∈ s, P j)
        (hP i (Finset.mem_insert_self i s))
        (fun m => ih (fun k hk => hP k (Finset.mem_insert_of_mem hk)) m) m

private theorem coeff_eval₂Hom_eq_sum {σ τ : Type*}
    (G : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) (m : τ →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m =
      ∑ u ∈ P.support, P.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff m := by
  classical
  have h : MvPolynomial.eval₂Hom MvPolynomial.C G P =
      ∑ u ∈ P.support,
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial u (P.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum _ _ _
  rw [h, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

private theorem coeff_nonneg_eval₂Hom {σ τ : Type*} [DecidableEq τ]
    (G : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ)
    (hG : ∀ i m, 0 ≤ (G i).coeff m) (hP : ∀ m, 0 ≤ P.coeff m)
    (m : τ →₀ ℕ) :
    0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m := by
  rw [coeff_eval₂Hom_eq_sum]
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (hP u)
    (coeff_nonneg_prod u.support (fun i => G i ^ u i)
      (fun i _ => coeff_nonneg_pow (hG i) (u i)) m)

private theorem coeff_substituted_pderiv_zero {n N : ℕ}
    (F : (Fin (n + 1) → ℕ) → ℝ) (β : (Fin n → ℕ) → ℝ)
    (hpure : ∀ α, (∀ j : Fin n, α (Fin.castSucc j) = 0) → F α = 0)
    (hβ0 : β 0 = 0) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β)
      (MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F))).coeff 0 = 0 := by
  classical
  let T := realFastPolynomial N β
  let R := realFastPolynomial N F
  let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T
  have hTzero : MvPolynomial.eval (fun _ : Fin n => 0) T = 0 := by
    rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq, realFastPolynomial_coeff]
    have hidx : (fun _ : Fin n => 0) = (0 : Fin n → ℕ) := by
      funext i
      rfl
    have hβzero : β (fun _ : Fin n => 0) = 0 := by
      rw [hidx, hβ0]
    simp [hβzero]
  have hTconst : MvPolynomial.constantCoeff T = 0 := by
    simpa only [MvPolynomial.eval_zero'] using hTzero
  have hEval : MvPolynomial.eval (fun _ : Fin n => 0)
      (MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.pderiv (Fin.last n) R)) =
        MvPolynomial.eval (fun _ : Fin (n + 1) => 0) (MvPolynomial.pderiv (Fin.last n) R) := by
    change MvPolynomial.eval (fun _ : Fin n => 0)
      (MvPolynomial.eval₂ MvPolynomial.C G (MvPolynomial.pderiv (Fin.last n) R)) = _
    rw [MvPolynomial.eval_eval₂]
    have hC : (MvPolynomial.eval (fun _ : Fin n => 0)).comp MvPolynomial.C =
        RingHom.id ℝ := by
      ext x
      simp
    rw [hC]
    have hGzero : (fun i : Fin (n + 1) =>
        MvPolynomial.eval (fun _ : Fin n => 0) (G i)) = fun _ => (0 : ℝ) := by
      funext i
      by_cases hi : i.val < n
      · simp [G, hi]
      · simp [G, hi, hTconst]
    rw [hGzero, MvPolynomial.eval₂_id]
  have hRcoeff : R.coeff (Finsupp.single (Fin.last n) 1) = 0 := by
    have hdeg : (∑ i : Fin (n + 1), (Finsupp.single (Fin.last n) (1 : ℕ)) i) = 1 := by
      simp
    rw [realFastPolynomial_coeff]
    by_cases hN : 1 ≤ N
    · rw [if_pos (by simpa [hdeg] using hN)]
      apply hpure
      intro j
      simp [Finsupp.single_apply]
    · have hN0 : N = 0 := by omega
      simp [hN0, hdeg]
  have hderivEval : MvPolynomial.eval (fun _ : Fin (n + 1) => 0)
      (MvPolynomial.pderiv (Fin.last n) R) = 0 := by
    rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
    simpa using hRcoeff
  have hcoeffEval : (MvPolynomial.eval₂Hom MvPolynomial.C G
      (MvPolynomial.pderiv (Fin.last n) R)).coeff 0 =
        MvPolynomial.eval (fun _ : Fin n => 0)
          (MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.pderiv (Fin.last n) R)) := by
    rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
  rw [hcoeffEval, hEval, hderivEval]

private theorem fastIndex_degree_pos {n : ℕ} {ν : Fin n → ℕ} (hν : ν ≠ 0) :
    0 < ∑ i, ν i := by
  by_contra h
  have hsum : ∑ i : Fin n, ν i = 0 := Nat.eq_zero_of_not_pos h
  apply hν
  funext i
  have hle : ν i ≤ ∑ j : Fin n, ν j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (ν j)) (Finset.mem_univ i)
  have hle0 : ν i ≤ 0 := by simpa [hsum] using hle
  change ν i = 0
  omega

private theorem eval_realFastPolynomial_le_scaled_tsum {n N : ℕ}
    (c : (Fin n → ℕ) → ℝ) (hc : ∀ ν, 0 ≤ c ν) (hc0 : c 0 = 0)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 ≤ r) (hrle : r ≤ r₀)
    (hs : Summable fun ν => c ν * r₀ ^ (∑ i, ν i)) :
    MvPolynomial.eval (fun _ : Fin n => r) (realFastPolynomial N c) ≤
      (r / r₀) * ∑' ν, c ν * r₀ ^ (∑ i, ν i) := by
  classical
  let q : ℝ := r / r₀
  have hq0 : 0 ≤ q := div_nonneg hr hr₀.le
  have hq1 : q ≤ 1 := (div_le_one₀ hr₀).2 hrle
  have hrEq : r = q * r₀ := by
    dsimp [q]
    field_simp
  have hpoint (ν : Fin n → ℕ) :
      c ν * r ^ (∑ i, ν i) ≤ q * (c ν * r₀ ^ (∑ i, ν i)) := by
    by_cases hν : ν = 0
    · simp [hν, hc0]
    have hdeg : 1 ≤ ∑ i, ν i := Nat.succ_le_iff.mpr (fastIndex_degree_pos hν)
    have hpow : q ^ (∑ i, ν i) ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0 hq1 hdeg
    have hrpow : r ^ (∑ i, ν i) =
        q ^ (∑ i, ν i) * r₀ ^ (∑ i, ν i) := by rw [hrEq, mul_pow]
    rw [hrpow]
    calc
      c ν * (q ^ (∑ i, ν i) * r₀ ^ (∑ i, ν i)) =
          (c ν * r₀ ^ (∑ i, ν i)) * q ^ (∑ i, ν i) := by ring
      _ ≤ (c ν * r₀ ^ (∑ i, ν i)) * q :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (hc ν) (pow_nonneg hr₀.le _))
      _ = q * (c ν * r₀ ^ (∑ i, ν i) ) := by ring
  have hmajor : Summable fun ν => q * (c ν * r₀ ^ (∑ i, ν i)) := hs.mul_left q
  have hsρ : Summable fun ν => c ν * r ^ (∑ i, ν i) :=
    Summable.of_nonneg_of_le
      (fun ν => mul_nonneg (hc ν) (pow_nonneg hr _)) hpoint hmajor
  calc
    MvPolynomial.eval (fun _ : Fin n => r) (realFastPolynomial N c) ≤
        ∑' ν, c ν * r ^ (∑ i, ν i) :=
      eval_realFastPolynomial_le_tsum N c r hr hc hsρ
    _ ≤ ∑' ν, q * (c ν * r₀ ^ (∑ i, ν i)) := hsρ.tsum_le_tsum hpoint hmajor
    _ = q * ∑' ν, c ν * r₀ ^ (∑ i, ν i) := by rw [tsum_mul_left]
    _ = (r / r₀) * ∑' ν, c ν * r₀ ^ (∑ i, ν i) := by rfl

/- Proof sketch. Let `P_N := (∂_v F_N)(X, B_N(X))`, with `F_N`, `B_N` the cuts at total degree `N`
(`realFastPolynomial`). Because `β 0 = 0`, `B_N` has no constant term, so the term
`X^{γ_f} B^{k-1}` of `γ = (γ_f, k)` only has degrees `≥ |γ| - 1`: the coefficient of `P_N` at `α`
is the same for all `N ≥ |α| + 1`, and for smaller `N` it is at most that value (nonnegative
coefficients). Put `a α :=` the coefficient of `P_{|α|+1}` at `α`. Nonnegativity is clear.
`a 0`: the constant term of `P_1` is `F` at the pure state increment of degree one, `0` by
`hpure`. Convolution: `residualCompositionLinear S F β' δ μ` is the coefficient at `μ` of
`P'_N · Δ_N` (`N = |μ|`, `P'` built from `β' ≤ β`, so `P'_N ≤ P_N ≤` the stable coefficients),
hence at most `Σ_{ν ≤ μ} a (μ - ν) δ ν` (`MvPolynomial.coeff_mul`, antidiagonal of `μ`); the term
`ν = μ` vanishes by `a 0 = 0`. Summability: for `0 < ρ ≤ ρ₀`,
`b(ρ) := Σ' ν, β ν ρ^{|ν|} ≤ (ρ / ρ₀) Σ' ν, β ν ρ₀^{|ν|}` (`β 0 = 0`). By `hFgeo`,
`P_N(ρ, …, ρ) ≤ Σ_k k B (A ρ)^{|α|} Cv^k b(ρ)^{k-1}`; choose `ρ` with
`(S.left.count + S.right.count) A ρ ≤ 1/2` and `Cv b(ρ) ≤ 1/2`; then every finite partial sum of
`a α ρ^{|α|}` is bounded by the value of the closed majorant
`B Cv (1 - Cv b)⁻² ∏_j (1 - A ρ)⁻¹` (`sum_coeff_mul_le_eval`, AdditiveB/Pending/MajorantEvalSum.lean),
hence summable (`summable_of_sum_le`). -/
/-- For a geometric field majorant vanishing at pure state increments and a common coefficient
majorant without constant term that converges at some radius, the linear composition majorant
of any smaller majorant is a convolution of the differences with one nonnegative kernel that
has no constant term and converges at some positive radius.
Source: `06-additive.tex:357–415,594–604`. -/
theorem residualCompositionLinear_le_convolution (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (hpure : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0) (B A Cv : ℝ)
    (hFgeo : ∀ α, F α ≤ B * A ^ (∑ j, α (Fin.castSucc j)) *
      Cv ^ α (Fin.last (S.left.count + S.right.count)))
    (β : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν) (hβ0 : β 0 = 0) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hβsum : Summable fun ν => β ν * ρ₀ ^ (∑ i, ν i)) :
    ∃ a : AdditiveFastIndex S → ℝ, (∀ α, 0 ≤ a α) ∧ a 0 = 0 ∧
      (∃ ρ : ℝ, 0 < ρ ∧ Summable fun α => a α * ρ ^ (∑ i, α i)) ∧
      ∀ (β' δ : AdditiveFastIndex S → ℝ), (∀ ν, 0 ≤ β' ν ∧ β' ν ≤ β ν) → (∀ ν, 0 ≤ δ ν) →
        ∀ μ, residualCompositionLinear S F β' δ μ ≤ ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν := by
  classical
  let n := S.left.count + S.right.count
  let Cβ : ℝ := ∑' ν, β ν * ρ₀ ^ (∑ i, ν i)
  have hCβ : 0 ≤ Cβ := by
    dsimp [Cβ]
    apply tsum_nonneg
    intro ν
    exact mul_nonneg (hβ ν) (pow_nonneg hρ₀.le _)
  have hpure0 : F (fun _ : Fin (n + 1) => 0) = 0 := by
    apply hpure
    intro j
    rfl
  have hB : 0 ≤ B := by
    have h := hFgeo (fun _ : Fin (n + 1) => 0)
    simpa [hpure0] using h
  let D : ℝ := |Cv| * Cβ / ρ₀
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K : ℝ := 1 + |A| + 8 * D
  have hK : 0 < K := by dsimp [K]; positivity
  let ρ : ℝ := min ρ₀ (1 / (2 * K))
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  have hρ0 : ρ ≤ ρ₀ := min_le_left _ _
  have hρK : ρ ≤ 1 / (2 * K) := min_le_right _ _
  have hAK : |A| ≤ K := by dsimp [K]; linarith [abs_nonneg A]
  have hAρ : |A| * ρ ≤ 1 / 2 := by
    calc
      |A| * ρ ≤ K * ρ := mul_le_mul_of_nonneg_right hAK hρ.le
      _ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hρK (le_of_lt hK)
      _ = 1 / 2 := by field_simp
  have hDK : D ≤ K / 8 := by dsimp [K]; nlinarith [abs_nonneg A]
  have hDρ : D * ρ ≤ 1 / 16 := by
    calc
      D * ρ ≤ (K / 8) * (1 / (2 * K)) :=
        mul_le_mul hDK hρK (by positivity) (by positivity)
      _ = 1 / 16 := by field_simp; norm_num
  have hCvQ : |Cv| * ((ρ / ρ₀) * Cβ) ≤ 1 / 4 := by
    have hfactor : |Cv| * ((ρ / ρ₀) * Cβ) = D * ρ := by
      dsimp [D]
      field_simp [ne_of_gt hρ₀]
    rw [hfactor]
    linarith
  let M : ℝ := B * |Cv| * 8 * 2 ^ n
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB (abs_nonneg Cv)) (by norm_num))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  let a : AdditiveFastIndex S → ℝ := fun α =>
    if α = 0 then 0 else M / ρ ^ (∑ i, α i)
  have ha : ∀ α, 0 ≤ a α := by
    intro α
    by_cases hzero : α = 0
    · simp [a, hzero]
    · simp [a, hzero]
      exact div_nonneg hM (pow_nonneg hρ.le _)
  have ha0 : a 0 = 0 := by simp [a]
  have hgeom := summable_geometric_fastIndex (n := n) (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hmajor : Summable fun α : AdditiveFastIndex S => M * (1 / 2 : ℝ) ^ (∑ i, α i) :=
    hgeom.mul_left M
  have haSummable : Summable fun α : AdditiveFastIndex S => a α * (ρ / 2) ^ (∑ i, α i) := by
    refine Summable.of_nonneg_of_le
      (f := fun α : AdditiveFastIndex S => M * (1 / 2 : ℝ) ^ (∑ i, α i))
      (g := fun α : AdditiveFastIndex S => a α * (ρ / 2) ^ (∑ i, α i)) ?_ ?_ hmajor
    · intro α
      exact mul_nonneg (ha α) (pow_nonneg (div_nonneg hρ.le (by norm_num)) _)
    · intro α
      by_cases hzero : α = 0
      · simp [a, hzero]
        positivity
      ·
        have haα : a α = M / ρ ^ (∑ i, α i) := by simp [a, hzero]
        rw [haα]
        have hratio : (M / ρ ^ (∑ i, α i)) * (ρ / 2) ^ (∑ i, α i) =
            M * (1 / 2 : ℝ) ^ (∑ i, α i) := by
          field_simp [ne_of_gt hρ]
          ring
        change (M / ρ ^ (∑ i, α i)) * (ρ / 2) ^ (∑ i, α i) ≤
          M * (1 / 2 : ℝ) ^ (∑ i, α i)
        rw [hratio]
  refine ⟨a, ha, ha0, ⟨ρ / 2, by positivity, ?_⟩, ?_⟩
  · simpa [div_pow] using haSummable
  · intro β' δ hβ' hδ μ
    let N := additiveFastDegree μ
    have hβ'nonneg : ∀ ν, 0 ≤ β' ν := fun ν => (hβ' ν).1
    have hβ'0 : β' 0 = 0 := by
      apply le_antisymm
      · simpa [hβ0] using (hβ' 0).2
      · exact (hβ' 0).1
    have hβ'sum : Summable fun ν => β' ν * ρ₀ ^ (∑ i, ν i) :=
      Summable.of_nonneg_of_le
        (fun ν => mul_nonneg (hβ'nonneg ν) (pow_nonneg hρ₀.le _))
        (fun ν => mul_le_mul_of_nonneg_right (hβ' ν).2 (pow_nonneg hρ₀.le _))
        hβsum
    have hβ'tsum : ∑' ν, β' ν * ρ₀ ^ (∑ i, ν i) ≤ Cβ := by
      dsimp [Cβ]
      exact hβ'sum.tsum_le_tsum
        (fun ν => mul_le_mul_of_nonneg_right (hβ' ν).2 (pow_nonneg hρ₀.le _)) hβsum
    have hT' : MvPolynomial.eval (fun _ : Fin n => ρ) (realFastPolynomial N β') ≤
        (ρ / ρ₀) * Cβ := by
      calc
        MvPolynomial.eval (fun _ : Fin n => ρ) (realFastPolynomial N β') ≤
            (ρ / ρ₀) * ∑' ν, β' ν * ρ₀ ^ (∑ i, ν i) :=
          eval_realFastPolynomial_le_scaled_tsum β' hβ'nonneg hβ'0 hρ₀ hρ.le hρ0 hβ'sum
        _ ≤ (ρ / ρ₀) * Cβ := mul_le_mul_of_nonneg_left hβ'tsum
          (div_nonneg hρ.le hρ₀.le)
    have hCvT' : |Cv| * MvPolynomial.eval (fun _ : Fin n => ρ)
        (realFastPolynomial N β') ≤ 1 / 4 := by
      calc
        |Cv| * MvPolynomial.eval (fun _ : Fin n => ρ) (realFastPolynomial N β') ≤
            |Cv| * ((ρ / ρ₀) * Cβ) :=
          mul_le_mul_of_nonneg_left hT' (abs_nonneg Cv)
        _ ≤ 1 / 4 := hCvQ
    let T := realFastPolynomial N β'
    let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
      if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T
    let R := realFastPolynomial N F
    let P : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.pderiv (Fin.last n) R)
    have hPval : MvPolynomial.eval (fun _ : Fin n => ρ) P ≤ M := by
      have h := eval_substituted_pderiv_le F β' hβ'nonneg B A Cv ρ
        hFgeo hB hAρ hρ.le hCvT'
      simpa [P, T, R, G, N, M, n] using h
    have hRcoeff : ∀ m, 0 ≤ R.coeff m := by
      intro m
      rw [realFastPolynomial_coeff]
      split_ifs with hm
      · exact hF (fun i => m i)
      · exact le_rfl
    have hDerivCoeff : ∀ m, 0 ≤ (MvPolynomial.pderiv (Fin.last n) R).coeff m := by
      intro m
      rw [MvPolynomial.coeff_pderiv]
      exact mul_nonneg (hRcoeff _)
        (add_nonneg (Nat.cast_nonneg (m (Fin.last n))) (by norm_num))
    have hTcoeff : ∀ m, 0 ≤ T.coeff m := by
      intro m
      rw [realFastPolynomial_coeff]
      split_ifs with hm
      · exact hβ'nonneg (fun i => m i)
      · exact le_rfl
    have hGcoeff : ∀ i m, 0 ≤ (G i).coeff m := by
      intro i m
      by_cases hi : i.val < n
      · simp only [G, dif_pos hi, MvPolynomial.coeff_X]
        split_ifs <;> simp
      · simpa [G, hi] using hTcoeff m
    have hPcoeff : ∀ m, 0 ≤ P.coeff m := by
      intro m
      exact coeff_nonneg_eval₂Hom G (MvPolynomial.pderiv (Fin.last n) R)
        hGcoeff hDerivCoeff m
    have hPzero : P.coeff 0 = 0 := by
      simpa [P, T, R, G, N] using
        coeff_substituted_pderiv_zero F β' hpure hβ'0
    have hPbound : ∀ α : AdditiveFastIndex S,
        P.coeff (Finsupp.equivFunOnFinite.symm α) ≤ a α := by
      intro α
      by_cases hzero : α = 0
      · have hm : Finsupp.equivFunOnFinite.symm α = (0 : Fin n →₀ ℕ) := by
          rw [hzero]
          ext i
          simp [Finsupp.equivFunOnFinite]
        have hcoeff0 : P.coeff (Finsupp.equivFunOnFinite.symm α) = 0 := by
          rw [hm, hPzero]
        rw [hzero] at hcoeff0
        rw [hzero]
        simpa [a] using hcoeff0.le
      · let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm α
        have hprod : ∏ i : Fin n, ρ ^ α i = ρ ^ (∑ i, α i) := by
          simpa using (Finset.prod_pow_eq_pow_sum (s := Finset.univ)
            (f := fun i : Fin n => α i) ρ)
        have hsum := sum_coeff_mul_le_eval P hPcoeff (fun _ : Fin n => ρ)
          (fun _ => hρ.le) ({m} : Finset (Fin n →₀ ℕ))
        have hcoefEval : P.coeff m * ρ ^ (∑ i, α i) ≤
            MvPolynomial.eval (fun _ : Fin n => ρ) P := by
          rw [Finset.sum_singleton] at hsum
          rw [Finsupp.coe_equivFunOnFinite_symm, hprod] at hsum
          simpa [m] using hsum
        have hcoefM : P.coeff m * ρ ^ (∑ i, α i) ≤ M := hcoefEval.trans hPval
        have hdiv : P.coeff m ≤ M / ρ ^ (∑ i, α i) :=
          (le_div_iff₀ (pow_pos hρ _)).2 hcoefM
        simpa [a, hzero, m] using hdiv
    let Q := realFastPolynomial N δ
    let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    let Dfin : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) := Finset.antidiagonal m
    let idx : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → AdditiveFastIndex S := fun d i => d.2 i
    let term : AdditiveFastIndex S → ℝ := fun ν => a (μ - ν) * δ ν
    change (P * Q).coeff m ≤ ∑ ν ∈ Finset.Iio μ, term ν
    rw [MvPolynomial.coeff_mul]
    have hpt : ∀ d ∈ Dfin, ∀ i : Fin n, d.1 i + d.2 i = μ i := by
      intro d hd i
      have hadd : d.1 + d.2 = m := Finset.mem_antidiagonal.mp (by simpa [Dfin] using hd)
      have hi := congrArg (fun v : Fin n →₀ ℕ => v i) hadd
      simpa [m, Finsupp.equivFunOnFinite] using hi
    have hQcoeff : ∀ d ∈ Dfin, Q.coeff d.2 = δ (idx d) := by
      intro d hd
      have hdeg : (∑ i : Fin n, d.2 i) ≤ N := by
        have hsum : (∑ i : Fin n, d.1 i) + ∑ i : Fin n, d.2 i =
            additiveFastDegree μ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hpt d hd i]
        have hsumN : (∑ i : Fin n, d.1 i) + ∑ i : Fin n, d.2 i = N := by
          simpa [N, additiveFastDegree] using hsum
        omega
      rw [realFastPolynomial_coeff, if_pos hdeg]
    have hsub : ∀ d ∈ Dfin, μ - idx d = fun i => d.1 i := by
      intro d hd
      funext i
      simp only [Pi.sub_apply, idx]
      have hi := hpt d hd i
      omega
    have hPterm : ∀ d ∈ Dfin,
        P.coeff d.1 * Q.coeff d.2 ≤ term (idx d) := by
      intro d hd
      let α₁ : AdditiveFastIndex S := fun i => d.1 i
      have hm₁ : Finsupp.equivFunOnFinite.symm α₁ = d.1 := by
        ext i
        simp [α₁, Finsupp.equivFunOnFinite]
      have hkernel : P.coeff d.1 ≤ a (μ - idx d) := by
        have h := hPbound α₁
        rw [hm₁] at h
        have hsub₁ : μ - idx d = α₁ := by
          funext i
          exact congrFun (hsub d hd) i
        rw [← hsub₁] at h
        exact h
      rw [hQcoeff d hd]
      exact mul_le_mul_of_nonneg_right hkernel (hδ (idx d))
    have hcoeffsum :
        (∑ d ∈ Dfin, P.coeff d.1 * Q.coeff d.2) ≤
          ∑ d ∈ Dfin, term (idx d) :=
      Finset.sum_le_sum fun d hd => hPterm d hd
    have hinj : Set.InjOn idx (↑Dfin : Set ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) := by
      intro d hd e he hde
      have hsecond : d.2 = e.2 := by
        ext i
        exact congrFun hde i
      have haddD : d.1 + d.2 = m := Finset.mem_antidiagonal.mp (by simpa [Dfin] using hd)
      have haddE : e.1 + e.2 = m := Finset.mem_antidiagonal.mp (by simpa [Dfin] using he)
      apply Prod.ext
      · ext i
        have hdpt := congrArg (fun v : Fin n →₀ ℕ => v i) haddD
        have hept := congrArg (fun v : Fin n →₀ ℕ => v i) haddE
        have hi := congrArg (fun v : Fin n →₀ ℕ => v i) hsecond
        simp only [Finsupp.add_apply] at hdpt hept
        omega
      · exact hsecond
    have himage : Dfin.image idx ⊆ Finset.Iic μ := by
      intro ν hν
      rcases Finset.mem_image.mp hν with ⟨d, hd, rfl⟩
      apply Finset.mem_Iic.mpr
      intro i
      have hi := hpt d hd i
      change d.2 i ≤ μ i
      omega
    have himageSum :
        (∑ d ∈ Dfin, term (idx d)) = ∑ ν ∈ Dfin.image idx, term ν := by
      symm
      exact Finset.sum_image hinj
    have htermNonneg : ∀ ν, 0 ≤ term ν := by
      intro ν
      exact mul_nonneg (ha (μ - ν)) (hδ ν)
    have hsumIic :
        (∑ ν ∈ Dfin.image idx, term ν) ≤ ∑ ν ∈ Finset.Iic μ, term ν :=
      Finset.sum_le_sum_of_subset_of_nonneg himage
        (fun ν _ _ => htermNonneg ν)
    have htermTop : term μ = 0 := by
      have hμsub : μ - μ = 0 := by
        ext i
        simp
      simp [term, hμsub, ha0]
    have hmemTop : μ ∈ Finset.Iic μ := Finset.mem_Iic.mpr le_rfl
    have hsumErase := Finset.sum_erase_add (Finset.Iic μ) term hmemTop
    have hIicIio : ∑ ν ∈ Finset.Iic μ, term ν = ∑ ν ∈ Finset.Iio μ, term ν := by
      calc
        ∑ ν ∈ Finset.Iic μ, term ν =
            (∑ ν ∈ (Finset.Iic μ).erase μ, term ν) + term μ := hsumErase.symm
        _ = ∑ ν ∈ Finset.Iio μ, term ν := by simp [htermTop]
    calc
      (∑ d ∈ Dfin, P.coeff d.1 * Q.coeff d.2)
          ≤ ∑ d ∈ Dfin, term (idx d) := hcoeffsum
      _ = ∑ ν ∈ Dfin.image idx, term ν := himageSum
      _ ≤ ∑ ν ∈ Finset.Iic μ, term ν := hsumIic
      _ = ∑ ν ∈ Finset.Iio μ, term ν := hIicIio

end Hilbert16.AdditiveB
