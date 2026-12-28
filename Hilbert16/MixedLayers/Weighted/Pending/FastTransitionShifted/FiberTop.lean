import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# The top fiber in a fiber composition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! Auxiliary facts about exponent weights and coefficient orders. -/

/-- Total degree of an exponent vector. -/
private def ftTotal {k : ℕ} (β : Fin k →₀ ℕ) : ℕ := ∑ i, β i

private lemma ftTotal_add {k : ℕ} (a b : Fin k →₀ ℕ) :
    ftTotal (a + b) = ftTotal a + ftTotal b := by
  simp [ftTotal, Finset.sum_add_distrib]

/-- Degree in the last variable of an exponent vector. -/
private def ftLast {k : ℕ} (β : Fin (k + 1) →₀ ℕ) : ℕ := β (Fin.last k)

private lemma ftLast_add {k : ℕ} (a b : Fin (k + 1) →₀ ℕ) :
    ftLast (a + b) = ftLast a + ftLast b := by
  simp [ftLast]

/-- Coefficients of a difference of polynomials. -/
private lemma ftCoeff_sub {σ : Type*} (m : σ →₀ ℕ) (p q : MvPolynomial σ ℂ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl

/-- All coefficients whose weight is below `K` vanish. -/
private def ftOrd {σ : Type*} (w : (σ →₀ ℕ) → ℕ) (K : ℕ) (p : MvPolynomial σ ℂ) : Prop :=
  ∀ β : σ →₀ ℕ, w β < K → p.coeff β = 0

private lemma ftOrd_bot {σ : Type*} (w : (σ →₀ ℕ) → ℕ) (p : MvPolynomial σ ℂ) :
    ftOrd w 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma ftOrd_zero_poly {σ : Type*} (w : (σ →₀ ℕ) → ℕ) (K : ℕ) :
    ftOrd w K (0 : MvPolynomial σ ℂ) :=
  fun β _ => by simp

private lemma ftOrd_add {σ : Type*} {w : (σ →₀ ℕ) → ℕ} {K : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : ftOrd w K p) (hq : ftOrd w K q) : ftOrd w K (p + q) := by
  intro β hβ
  rw [MvPolynomial.coeff_add, hp β hβ, hq β hβ, add_zero]

private lemma ftOrd_sub {σ : Type*} {w : (σ →₀ ℕ) → ℕ} {K : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : ftOrd w K p) (hq : ftOrd w K q) : ftOrd w K (p - q) := by
  intro β hβ
  rw [ftCoeff_sub, hp β hβ, hq β hβ, sub_zero]

private lemma ftOrd_of_le {σ : Type*} {w : (σ →₀ ℕ) → ℕ} {K L : ℕ} {p : MvPolynomial σ ℂ}
    (hKL : K ≤ L) (hp : ftOrd w L p) : ftOrd w K p :=
  fun β hβ => hp β (lt_of_lt_of_le hβ hKL)

private lemma ftOrd_mul {σ : Type*} {w : (σ →₀ ℕ) → ℕ} (hw : ∀ a b, w (a + b) = w a + w b)
    {K L : ℕ} {p q : MvPolynomial σ ℂ} (hp : ftOrd w K p) (hq : ftOrd w L q) :
    ftOrd w (K + L) (p * q) := by
  classical
  intro β hβ
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hxβ : x.1 + x.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : w x.1 < K
  · rw [hp x.1 h1, zero_mul]
  · have h2 : w x.2 < L := by
      rw [← hxβ, hw] at hβ
      omega
    rw [hq x.2 h2, mul_zero]

private lemma ftOrd_pow {σ : Type*} {w : (σ →₀ ℕ) → ℕ} (hw : ∀ a b, w (a + b) = w a + w b)
    {K : ℕ} {p : MvPolynomial σ ℂ} (hp : ftOrd w K p) (i : ℕ) :
    ftOrd w (i * K) (p ^ i) := by
  induction i with
  | zero => simpa using ftOrd_bot w (1 : MvPolynomial σ ℂ)
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ftOrd_mul hw ih hp

private lemma ftOrd_sum {σ ι : Type*} {w : (σ →₀ ℕ) → ℕ} {K : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℂ) (h : ∀ i ∈ s, ftOrd w K (f i)) :
    ftOrd w K (∑ i ∈ s, f i) :=
  Finset.sum_induction f (ftOrd w K) (fun _ _ ha hb => ftOrd_add ha hb)
    (ftOrd_zero_poly w K) h

/-- Coefficients of a finite fast polynomial: the given array below the total-degree cutoff, zero above. -/
private lemma ftFFP_coeff {k : ℕ} (N : ℕ) (c : (Fin k → ℕ) → ℂ) (m : Fin k →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin k → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin k → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin k → Fin (N + 1)) : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin k) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin k, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin k → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin k → Fin (N + 1)} (he : e μ = m) : μ = μm := by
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
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      apply hN
      rw [← he]
      simpa [e] using hμN
    simp [hnot]

/-- The coefficient of a last-variable-free polynomial pushed into the last-variable ring at a
exponent with last entry `0`. -/
private lemma ftRename_zero_last {k : ℕ} (W : MvPolynomial (Fin k) ℂ) :
    ∀ β : Fin (k + 1) →₀ ℕ, β (Fin.last k) ≠ 0 →
      (MvPolynomial.rename (Fin.castSucc : Fin k → Fin (k + 1)) W).coeff β = 0 := by
  classical
  induction W using MvPolynomial.induction_on with
  | C a =>
    intro β hβ
    have hne : (0 : Fin (k + 1) →₀ ℕ) ≠ β := by
      intro h
      apply hβ
      rw [← h]
      simp
    rw [MvPolynomial.rename_C, MvPolynomial.coeff_C, if_neg hne]
  | add p q hp hq =>
    intro β hβ
    rw [map_add, MvPolynomial.coeff_add, hp β hβ, hq β hβ, add_zero]
  | mul_X p j hp =>
    intro β hβ
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.coeff_mul_X']
    split_ifs with hj
    · apply hp
      have hne : Fin.castSucc j ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne, tsub_zero]
      exact hβ
    · rfl

/-- Coefficients of the image of a polynomial under the inclusion of the first `k` variables. -/
private lemma ftRename_coeff {k : ℕ} (W : MvPolynomial (Fin k) ℂ) (β : Fin (k + 1) →₀ ℕ) :
    (MvPolynomial.rename (Fin.castSucc : Fin k → Fin (k + 1)) W).coeff β =
      if β (Fin.last k) = 0 then
        W.coeff (Finsupp.equivFunOnFinite.symm (fun i => β (Fin.castSucc i))) else 0 := by
  classical
  split_ifs with h
  · have hnr : Fin.last k ∉ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne hi
    have hβ : β = (Finsupp.equivFunOnFinite.symm (fun i => β (Fin.castSucc i))).mapDomain
        (Fin.castSucc : Fin k → Fin (k + 1)) := by
      ext j
      induction j using Fin.lastCases with
      | last =>
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnr, h]
      | cast i =>
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective k)]
        simp
    conv_lhs => rw [hβ]
    exact MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective k) W _
  · exact ftRename_zero_last W β h

/-- The inclusion of the polynomial ring in the first `k` variables into the ring in `k + 1`. -/
private def ftIota (k : ℕ) : MvPolynomial (Fin k) ℂ →+* MvPolynomial (Fin (k + 1)) ℂ :=
  (MvPolynomial.rename (Fin.castSucc : Fin k → Fin (k + 1))).toRingHom

private lemma ftIota_apply {k : ℕ} (W : MvPolynomial (Fin k) ℂ) :
    ftIota k W = MvPolynomial.rename Fin.castSucc W := rfl

private lemma ftIota_C (k : ℕ) (r : ℂ) : ftIota k (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [ftIota_apply, MvPolynomial.rename_C]

/-- Coefficients of the product of the included polynomial with a power of the last variable. -/
private lemma ftShift_coeff {k : ℕ} (W : MvPolynomial (Fin k) ℂ) (m : ℕ)
    (β : Fin (k + 1) →₀ ℕ) :
    (ftIota k W * MvPolynomial.monomial (Finsupp.single (Fin.last k) m) 1).coeff β =
      if β (Fin.last k) = m then
        W.coeff (Finsupp.equivFunOnFinite.symm (fun i => β (Fin.castSucc i))) else 0 := by
  classical
  rw [ftIota_apply, mul_comm, MvPolynomial.coeff_monomial_mul', ftRename_coeff]
  by_cases hs : Finsupp.single (Fin.last k) m ≤ β
  · have hle : m ≤ β (Fin.last k) := Finsupp.single_le_iff.mp hs
    have hlast : (β - Finsupp.single (Fin.last k) m) (Fin.last k) = β (Fin.last k) - m := by
      simp
    have hcast : ∀ i : Fin k,
        (β - Finsupp.single (Fin.last k) m) (Fin.castSucc i) = β (Fin.castSucc i) := by
      intro i
      simp [Finsupp.single_apply, (Fin.castSucc_lt_last i).ne]
    rw [if_pos hs, one_mul]
    simp only [hlast, hcast]
    by_cases h : β (Fin.last k) = m
    · rw [if_pos (show β (Fin.last k) - m = 0 by omega), if_pos h]
    · rw [if_neg (show ¬ (β (Fin.last k) - m = 0) by omega), if_neg h]
  · rw [if_neg hs]
    have hne : ¬ β (Fin.last k) = m := by
      intro h
      apply hs
      rw [Finsupp.single_le_iff]
      omega
    rw [if_neg hne]

/-- Coefficients of a fiber polynomial. -/
private lemma ftFiber_coeff (S : MixedSpec) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (N : ℕ) (β : Fin (S.left.count + S.right.count + 1) →₀ ℕ) :
    (mixedFiberPolynomial S φ t N).coeff β =
      if ∑ i, β i ≤ N then
        (if β (Fin.last (S.left.count + S.right.count)) = 0 then
          φ (fun i => β (Fin.castSucc i))
        else t (β (Fin.last (S.left.count + S.right.count))) (fun i => β (Fin.castSucc i)))
      else 0 := by
  unfold mixedFiberPolynomial
  rw [ftFFP_coeff]
  rfl

private lemma ftRot_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) (Fin.castSucc i) = i.succ := by
  apply Fin.ext
  have hk : Fin.castSucc i = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext rfl
  rw [hk]
  simpa using congrArg Fin.val (finRotate_of_lt (n := n) (k := i.val) i.isLt)

/-- Evaluating a composition with the last variable replaced by a fiber polynomial. -/
private lemma ftComp_eval {n : ℕ} {B : Type*} [CommRing B] (c : ℂ →+* B)
    (ι : MvPolynomial (Fin n) ℂ →+* B) (hι : ∀ r : ℂ, ι (MvPolynomial.C r) = c r)
    (g : Fin (n + 1) → B) (P : B)
    (hg : ∀ k : Fin n, g (Fin.castSucc k) = ι (MvPolynomial.X k))
    (hl : g (Fin.last n) = P) (T : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.eval₂Hom c g T =
      (Polynomial.map ι
        (MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.rename (finRotate (n + 1)) T))).eval P := by
  classical
  let fL : MvPolynomial (Fin (n + 1)) ℂ →+* B := MvPolynomial.eval₂Hom c g
  let fR : MvPolynomial (Fin (n + 1)) ℂ →+* B :=
    (Polynomial.evalRingHom P).comp ((Polynomial.mapRingHom ι).comp
      ((MvPolynomial.finSuccEquiv ℂ n).toRingHom.comp
        (MvPolynomial.rename (finRotate (n + 1))).toRingHom))
  have hmap : fL = fR := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [fL, fR, MvPolynomial.finSuccEquiv_apply, Polynomial.evalRingHom, Polynomial.map_C, hι]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have hrot : finRotate (n + 1) (Fin.last n) = 0 := finRotate_last
        simp [fL, fR, hl, hrot, MvPolynomial.finSuccEquiv_X_zero]
      | cast k =>
        simp [fL, fR, hg, ftRot_castSucc, MvPolynomial.finSuccEquiv_X_succ]
  have := congrArg (fun f : MvPolynomial (Fin (n + 1)) ℂ →+* B => f T) hmap
  simpa [fL, fR] using this

private lemma ftAppend_last {k : ℕ} (β : Fin k → ℕ) (j : ℕ) :
    Fin.append β (fun _ : Fin 1 => j) (Fin.last k) = j := by
  have h : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
  rw [h, Fin.append_right]

private lemma ftAppend_castSucc {k : ℕ} (β : Fin k → ℕ) (j : ℕ) (i : Fin k) :
    Fin.append β (fun _ : Fin 1 => j) (Fin.castSucc i) = β i :=
  Fin.append_left β _ i

/-- Coefficients of the last-variable polynomial obtained by rotating the variables. -/
private lemma ftRot_coeff {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ) (j : ℕ) (β : Fin n →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.rename (finRotate (n + 1)) T)).coeff j).coeff β =
      T.coeff (Finsupp.equivFunOnFinite.symm (Fin.append (fun k => β k) (fun _ : Fin 1 => j))) := by
  classical
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  obtain ⟨d, hd⟩ : ∃ d : Fin (n + 1) →₀ ℕ,
      d = Finsupp.mapDomain (finRotate (n + 1)).symm (Finsupp.cons j β) := ⟨_, rfl⟩
  have hrd : Finsupp.mapDomain (finRotate (n + 1)) d = Finsupp.cons j β := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply, hd, Finsupp.mapDomain_equiv_apply]
    simp
  rw [← hrd, MvPolynomial.coeff_rename_mapDomain _ (finRotate (n + 1)).injective T d]
  congr 1
  ext x
  rw [hd, Finsupp.mapDomain_equiv_apply]
  simp only [Equiv.symm_symm, Finsupp.coe_equivFunOnFinite_symm]
  induction x using Fin.lastCases with
  | last => simp [finRotate_last, ftAppend_last]
  | cast i => simp [ftRot_castSucc, ftAppend_castSucc]

/-- The polynomial in the last variable of the Taylor coefficients of a state family. -/
private def ftQ (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (N : ℕ) :
    Polynomial (MvPolynomial (Fin (S.left.count + S.right.count)) ℂ) :=
  MvPolynomial.finSuccEquiv ℂ (S.left.count + S.right.count)
    (MvPolynomial.rename (finRotate (S.left.count + S.right.count + 1))
      (mixedStateTaylorPolynomial S F N))

private lemma ftQ_coeff (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (N j : ℕ)
    (β : Fin (S.left.count + S.right.count) →₀ ℕ) :
    ((ftQ S F N).coeff j).coeff β =
      if ftTotal β + j ≤ N then iteratedDeriv j (F (fun i => β i)) 0 / (j.factorial : ℂ)
      else 0 := by
  unfold ftQ
  rw [ftRot_coeff, mixedStateTaylorPolynomial, ftFFP_coeff]
  have hsum : ∑ i, (Finsupp.equivFunOnFinite.symm
      (Fin.append (fun k => β k) (fun _ : Fin 1 => j))) i = ftTotal β + j := by
    simp [ftTotal, Fin.sum_univ_castSucc, ftAppend_castSucc, ftAppend_last]
  rw [hsum]
  by_cases h : ftTotal β + j ≤ N
  · simp [h, ftAppend_last, Fin.append_left]
  · simp [h]

/-- The state composition is the coefficient of a polynomial evaluation. -/
private lemma ftState_eval (S : MixedSpec) (G : MixedFastIndex S → ℂ → ℂ)
    (φ : MixedFastIndex S → ℂ) (α : MixedFastIndex S) :
    mixedStateComposition S G φ α =
      ((ftQ S G (additiveFastDegree α)).eval
        (finiteFastPolynomial (additiveFastDegree α) φ)).coeff
        (Finsupp.equivFunOnFinite.symm α) := by
  have hg : ∀ k : Fin (S.left.count + S.right.count),
      (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then
          (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin (S.left.count + S.right.count)) ℂ)
        else finiteFastPolynomial (additiveFastDegree α) φ) (Fin.castSucc k) =
        (RingHom.id _) (MvPolynomial.X k) := by
    intro k
    simp
  have hl : (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then
          (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin (S.left.count + S.right.count)) ℂ)
        else finiteFastPolynomial (additiveFastDegree α) φ) (Fin.last _) =
        finiteFastPolynomial (additiveFastDegree α) φ := by
    simp
  have key := ftComp_eval (B := MvPolynomial (Fin (S.left.count + S.right.count)) ℂ)
    MvPolynomial.C (RingHom.id _) (fun _ => rfl)
    (fun i : Fin (S.left.count + S.right.count + 1) =>
      if h : i.val < S.left.count + S.right.count then
        (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin (S.left.count + S.right.count)) ℂ)
      else finiteFastPolynomial (additiveFastDegree α) φ)
    (finiteFastPolynomial (additiveFastDegree α) φ) hg hl
    (mixedStateTaylorPolynomial S G (additiveFastDegree α))
  unfold mixedStateComposition
  dsimp only
  rw [key, Polynomial.map_id]
  rfl

/-- A polynomial in the first `k` variables with zero constant term has no coefficients of total
degree zero. -/
private lemma ftFFP_order_one {k : ℕ} (N : ℕ) (φ : (Fin k → ℕ) → ℂ) (hφ0 : φ 0 = 0) :
    ftOrd ftTotal 1 (finiteFastPolynomial N φ) := by
  intro γ hγ
  have h0 : ∑ i, γ i = 0 := by
    unfold ftTotal at hγ
    omega
  have hγ0 : γ = 0 := by
    ext i
    have := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    simpa using this
  subst hγ0
  rw [ftFFP_coeff]
  show (if ∑ i, (0 : Fin k →₀ ℕ) i ≤ N then φ 0 else 0) = 0
  rw [hφ0]
  split_ifs <;> rfl

/-- Two truncations of a finite fast polynomial agree in low total degree. -/
private lemma ftFFP_trunc {k : ℕ} (φ : (Fin k → ℕ) → ℂ) {a b K : ℕ}
    (ha : K ≤ a + 1) (hb : K ≤ b + 1) :
    ftOrd ftTotal K (finiteFastPolynomial a φ - finiteFastPolynomial b φ) := by
  intro γ hγ
  unfold ftTotal at hγ
  rw [ftCoeff_sub, ftFFP_coeff, ftFFP_coeff]
  have h1 : ∑ i, γ i ≤ a := by omega
  have h2 : ∑ i, γ i ≤ b := by omega
  rw [if_pos h1, if_pos h2, sub_self]

/-- Difference of evaluations of two polynomials at close points, with coefficient agreement. -/
private lemma ftEval_sub {n : ℕ} (f₁ f₂ : Polynomial (MvPolynomial (Fin n) ℂ))
    (x₁ x₂ : MvPolynomial (Fin n) ℂ) (K : ℕ)
    (hx₁ : ftOrd ftTotal 1 x₁) (hx : ftOrd ftTotal K (x₁ - x₂))
    (hf : ∀ (i : ℕ) (β : Fin n →₀ ℕ), ftTotal β + i < K →
      (f₁.coeff i).coeff β = (f₂.coeff i).coeff β) :
    ftOrd ftTotal K (f₁.eval x₁ - f₂.eval x₂) := by
  classical
  have hM1 : f₁.natDegree < f₁.natDegree + f₂.natDegree + 1 := by omega
  have hM2 : f₂.natDegree < f₁.natDegree + f₂.natDegree + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hM1, Polynomial.eval_eq_sum_range' hM2,
    ← Finset.sum_sub_distrib]
  apply ftOrd_sum
  intro i _
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow x₁ x₂ i
  have hsplit : f₁.coeff i * x₁ ^ i - f₂.coeff i * x₂ ^ i =
      (f₁.coeff i - f₂.coeff i) * x₁ ^ i + (x₁ - x₂) * (f₂.coeff i * r) := by
    linear_combination f₂.coeff i * hr
  rw [hsplit]
  apply ftOrd_add
  · have hA : ftOrd ftTotal (K - i) (f₁.coeff i - f₂.coeff i) := by
      intro β hβ
      have hβ' : ftTotal β + i < K := by omega
      rw [ftCoeff_sub, hf i β hβ', sub_self]
    exact ftOrd_of_le (by omega) (ftOrd_mul ftTotal_add hA (ftOrd_pow ftTotal_add hx₁ i))
  · have hB := ftOrd_mul ftTotal_add hx (ftOrd_bot ftTotal (f₂.coeff i * r))
    rw [add_zero] at hB
    exact hB

/-- Evaluation at a point commutes with a ring homomorphism applied to the coefficients. -/
private lemma ftMapEval {R' S' : Type*} [CommRing R'] [CommRing S'] (ι : R' →+* S')
    (f : Polynomial R') (x : R') : ι (f.eval x) = (f.map ι).eval (ι x) := by
  rw [Polynomial.eval_map]
  unfold Polynomial.eval
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

/-- Taylor coefficients of a derivative. -/
private lemma ftIter_deriv (F : ℂ → ℂ) (i : ℕ) :
    iteratedDeriv i (deriv F) 0 / (i.factorial : ℂ) =
      ((i : ℂ) + 1) * (iteratedDeriv (i + 1) F 0 / ((i + 1).factorial : ℂ)) := by
  have h : iteratedDeriv (i + 1) F 0 = iteratedDeriv i (deriv F) 0 := by
    rw [iteratedDeriv_succ']
  rw [← h, Nat.factorial_succ]
  have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hi : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  push_cast
  field_simp

private lemma ftCoeff_mul_natPlusOne {k : ℕ} (p : MvPolynomial (Fin k) ℂ) (i : ℕ)
    (β : Fin k →₀ ℕ) :
    (p * ((i : MvPolynomial (Fin k) ℂ) + 1)).coeff β = p.coeff β * ((i : ℂ) + 1) := by
  have h : ((i : MvPolynomial (Fin k) ℂ) + 1) = MvPolynomial.C ((i : ℂ) + 1) := by simp
  rw [h, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

/-- The derivative of the state Taylor polynomial, evaluated at the truncated fast fiber,
agrees with the state composition of the derivative up to total degree `d`. -/
private lemma ftState_order (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    (φ : MixedFastIndex S → ℂ) (hφ0 : φ 0 = 0) (N d : ℕ) (hdN : d + 1 ≤ N) :
    ftOrd ftTotal (d + 1)
      (((Polynomial.derivative (ftQ S F N)).eval (finiteFastPolynomial N φ)) -
        finiteFastPolynomial d
          (fun α => mixedStateComposition S (fun κ v => deriv (F κ) v) φ α)) := by
  classical
  intro β hβ
  have hfD : ftOrd ftTotal (d + 1)
      ((Polynomial.derivative (ftQ S F N)).eval (finiteFastPolynomial N φ) -
        (ftQ S (fun κ v => deriv (F κ) v) d).eval (finiteFastPolynomial d φ)) := by
    apply ftEval_sub _ _ _ _ (d + 1) (ftFFP_order_one N φ hφ0)
      (ftFFP_trunc φ (a := N) (b := d) (by omega) (by omega))
    intro i γ hγ
    rw [Polynomial.coeff_derivative, ftCoeff_mul_natPlusOne, ftQ_coeff S F N,
      ftQ_coeff S (fun κ v => deriv (F κ) v) d]
    rw [if_pos (show ftTotal γ + (i + 1) ≤ N by omega),
      if_pos (show ftTotal γ + i ≤ d by omega)]
    beta_reduce
    rw [ftIter_deriv]
    ring
  have hB : ftOrd ftTotal (ftTotal β + 1)
      ((ftQ S (fun κ v => deriv (F κ) v) (ftTotal β)).eval (finiteFastPolynomial (ftTotal β) φ) -
        (ftQ S (fun κ v => deriv (F κ) v) d).eval (finiteFastPolynomial d φ)) := by
    apply ftEval_sub _ _ _ _ (ftTotal β + 1) (ftFFP_order_one _ φ hφ0)
      (ftFFP_trunc φ (a := ftTotal β) (b := d) (by omega) (by omega))
    intro i γ hγ
    rw [ftQ_coeff _ _ _ _ _, ftQ_coeff _ _ _ _ _]
    rw [if_pos (show ftTotal γ + i ≤ ftTotal β by omega),
      if_pos (show ftTotal γ + i ≤ d by omega)]
  have c1 := hfD β hβ
  have c2 := hB β (by omega)
  rw [ftCoeff_sub] at c1 c2
  have c3 : (finiteFastPolynomial d
      (fun α => mixedStateComposition S (fun κ v => deriv (F κ) v) φ α)).coeff β =
      ((ftQ S (fun κ v => deriv (F κ) v) (ftTotal β)).eval
        (finiteFastPolynomial (ftTotal β) φ)).coeff β := by
    rw [ftFFP_coeff, if_pos (show ∑ i, β i ≤ d by unfold ftTotal at hβ; omega)]
    rw [ftState_eval]
    simp [ftTotal, additiveFastDegree]
  rw [ftCoeff_sub, c3]
  linear_combination c1 - c2

/-- The fiber polynomial of orders up to `m` differs from the fiber polynomial of orders below `m`
by the `m`-th fiber times the power of the last variable; the difference has no terms of last
degree at most `m` other than that one. -/
private lemma ftFiber_top_order (S : MixedSpec) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ftOrd ftLast (m + 1)
      (mixedFiberPolynomial S φ t (m + d) -
        (mixedFiberPolynomial S φ (fun k ν => if k < m then t k ν else 0) (m + d) +
          ftIota (S.left.count + S.right.count) (finiteFastPolynomial d (t m)) *
            MvPolynomial.monomial
              (Finsupp.single (Fin.last (S.left.count + S.right.count)) m) 1)) := by
  intro β hβ
  have hℓ : β (Fin.last (S.left.count + S.right.count)) ≤ m := by
    unfold ftLast at hβ
    omega
  have hsum : ∑ i, β i =
      ∑ i, β (Fin.castSucc i) + β (Fin.last (S.left.count + S.right.count)) :=
    Fin.sum_univ_castSucc _
  rw [ftCoeff_sub, MvPolynomial.coeff_add, ftShift_coeff, ftFiber_coeff, ftFiber_coeff,
    ftFFP_coeff]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  by_cases h0 : β (Fin.last (S.left.count + S.right.count)) = 0
  · have hm0 : β (Fin.last (S.left.count + S.right.count)) ≠ m := by omega
    have hm0' : (0 : ℕ) ≠ m := by omega
    simp [h0, hm0, hm0']
  · by_cases hlt : β (Fin.last (S.left.count + S.right.count)) < m
    · have hne : β (Fin.last (S.left.count + S.right.count)) ≠ m := by omega
      simp [hlt, hne, h0]
    · have heq : β (Fin.last (S.left.count + S.right.count)) = m := by omega
      have hiff : (∑ i, β i ≤ m + d) ↔ (∑ i, β (Fin.castSucc i) ≤ d) := by omega
      have hm0 : m ≠ 0 := by omega
      by_cases hc : ∑ i, β (Fin.castSucc i) ≤ d
      · simp [heq, hlt, hiff, hm0, hc]
      · simp [heq, hlt, hiff, hm0, hc]

/-- The fiber polynomial of orders below `m` agrees with the lower-order truncation of the fiber
polynomial up to last degree zero, where both have only the fiber of order zero. -/
private lemma ftFiber_bottom (S : MixedSpec) (φ : MixedFastIndex S → ℂ)
    (t : ℕ → MixedFastIndex S → ℂ) (m d : ℕ) :
    ftOrd ftLast 1
      (mixedFiberPolynomial S φ (fun k ν => if k < m then t k ν else 0) (m + d) -
        ftIota (S.left.count + S.right.count) (finiteFastPolynomial (m + d) φ)) := by
  intro β hβ
  have hℓ : β (Fin.last (S.left.count + S.right.count)) = 0 := by
    unfold ftLast at hβ
    omega
  have hsum : ∑ i, β i = ∑ i, β (Fin.castSucc i) := by
    rw [Fin.sum_univ_castSucc, hℓ, add_zero]
  rw [ftCoeff_sub, ftFiber_coeff, ftIota_apply, ftRename_coeff, ftFFP_coeff]
  simp [hℓ, hsum]

/-- Second-order Taylor expansion of the evaluation of a polynomial at a sum. -/
private lemma ftTaylor {A : Type*} [CommRing A] (f : Polynomial A) (x y : A) :
    ∃ r : A, f.eval (x + y) = f.eval x + (Polynomial.derivative f).eval x * y + y ^ 2 * r := by
  induction f using Polynomial.induction_on
  next a => exact ⟨0, by simp⟩
  next p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    rw [hr, hs]
    ring
  next n a ih =>
    obtain ⟨r, hr⟩ := ih
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C a * Polynomial.X ^ n = G at hr ⊢
    refine ⟨(Polynomial.derivative G).eval x + (x + y) * r, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_mul,
      Polynomial.derivative_X, mul_one, Polynomial.eval_add]
    rw [hr]
    ring

/-- Core reduction: the coefficient at fiber order `m` of the composition with the top fiber equals
the coefficient of the composition with the lower fibers plus the product of the derivative
composition with the top fiber. -/
private lemma ftCore {n m K : ℕ} (hm : 1 ≤ m) (q : Polynomial (MvPolynomial (Fin n) ℂ))
    (P P1 : MvPolynomial (Fin (n + 1)) ℂ) (φN Sg W : MvPolynomial (Fin n) ℂ)
    (μ : Fin n → ℕ) (hμ : ∑ i, μ i < K)
    (h1 : ftOrd ftLast (m + 1)
      (P - (P1 + ftIota n W * MvPolynomial.monomial (Finsupp.single (Fin.last n) m) 1)))
    (h2 : ftOrd ftLast 1 (P1 - ftIota n φN))
    (h3 : ftOrd ftTotal K (Polynomial.eval φN (Polynomial.derivative q) - Sg)) :
    ((Polynomial.map (ftIota n) q).eval P).coeff
        (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))) =
      ((Polynomial.map (ftIota n) q).eval P1).coeff
          (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))) +
        (Sg * W).coeff (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  obtain ⟨D0, hD0⟩ : ∃ D0 : MvPolynomial (Fin (n + 1)) ℂ,
      D0 = ftIota n W * MvPolynomial.monomial (Finsupp.single (Fin.last n) m) 1 := ⟨_, rfl⟩
  obtain ⟨dA, hdA⟩ : ∃ dA : Fin (n + 1) →₀ ℕ,
      dA = Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m)) := ⟨_, rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin (n + 1) →₀ ℕ,
      idx = Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => 0)) := ⟨_, rfl⟩
  rw [← hdA]
  rw [← hD0] at h1
  have hdA_eq : dA = idx + Finsupp.single (Fin.last n) m := by
    rw [hdA, hidx]
    ext j
    induction j using Fin.lastCases with
    | last => simp [ftAppend_last, Finsupp.single_apply]
    | cast i =>
      simp [ftAppend_castSucc, Finsupp.single_apply, (Fin.castSucc_lt_last i).ne']
  have hdAl : ftLast dA = m := by
    rw [hdA]
    simp [ftLast, ftAppend_last]
  have hidxl : idx (Fin.last n) = 0 := by
    rw [hidx]
    simp [ftAppend_last]
  have hD0o : ftOrd ftLast m D0 := by
    intro β hβ
    rw [hD0, ftShift_coeff, if_neg]
    intro h
    unfold ftLast at hβ
    omega
  have hD0sq : ftOrd ftLast (m + m) (D0 ^ 2) := by
    rw [sq]
    exact ftOrd_mul ftLast_add hD0o hD0o
  obtain ⟨κ, hκ⟩ := ftTaylor (Polynomial.map (ftIota n) q) P1 D0
  have hκD : ftOrd ftLast (m + 1) (D0 ^ 2 * κ) :=
    ftOrd_of_le (by omega) (ftOrd_mul ftLast_add hD0sq (ftOrd_bot ftLast κ))
  have step1 : ((Polynomial.map (ftIota n) q).eval P).coeff dA =
      ((Polynomial.map (ftIota n) q).eval (P1 + D0)).coeff dA := by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub P (P1 + D0) (Polynomial.map (ftIota n) q)
    have hz : ftOrd ftLast (m + 1)
        ((Polynomial.map (ftIota n) q).eval P -
          (Polynomial.map (ftIota n) q).eval (P1 + D0)) := by
      rw [hc]
      have := ftOrd_mul ftLast_add h1 (ftOrd_bot ftLast c)
      rw [add_zero] at this
      exact this
    have h0 := hz dA (by rw [hdAl]; omega)
    rw [ftCoeff_sub, sub_eq_zero] at h0
    exact h0
  have step2 : ((Polynomial.map (ftIota n) q).eval (P1 + D0)).coeff dA =
      ((Polynomial.map (ftIota n) q).eval P1).coeff dA +
        (((Polynomial.derivative (Polynomial.map (ftIota n) q)).eval P1) * D0).coeff dA := by
    rw [hκ, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hκD dA (by rw [hdAl]; omega),
      add_zero]
  have hGD : (((Polynomial.derivative (Polynomial.map (ftIota n) q)).eval P1) * D0).coeff dA =
      (((Polynomial.map (ftIota n) (Polynomial.derivative q)).eval P1) * ftIota n W).coeff idx := by
    rw [Polynomial.derivative_map, hD0, ← mul_assoc, hdA_eq, MvPolynomial.coeff_mul_monomial,
      mul_one]
  have hGd : ftOrd ftLast 1
      ((Polynomial.map (ftIota n) (Polynomial.derivative q)).eval P1 -
        ftIota n (Polynomial.eval φN (Polynomial.derivative q))) := by
    rw [ftMapEval (ftIota n) (Polynomial.derivative q) φN]
    obtain ⟨c', hc'⟩ := Polynomial.sub_dvd_eval_sub P1 (ftIota n φN)
      (Polynomial.map (ftIota n) (Polynomial.derivative q))
    rw [hc']
    have := ftOrd_mul ftLast_add h2 (ftOrd_bot ftLast c')
    rw [add_zero] at this
    exact this
  have hsplit : ((Polynomial.map (ftIota n) (Polynomial.derivative q)).eval P1) * ftIota n W =
      ((Polynomial.map (ftIota n) (Polynomial.derivative q)).eval P1 -
        ftIota n (Polynomial.eval φN (Polynomial.derivative q))) * ftIota n W +
        ftIota n (Polynomial.eval φN (Polynomial.derivative q) * W) := by
    rw [map_mul]
    ring
  have hz3 := ftOrd_mul ftLast_add hGd (ftOrd_bot ftLast (ftIota n W))
  rw [add_zero] at hz3
  have hfun : (fun i => idx (Fin.castSucc i)) = μ := by
    funext i
    simp [hidx, ftAppend_castSucc]
  have step3 : (((Polynomial.map (ftIota n) (Polynomial.derivative q)).eval P1) *
      ftIota n W).coeff idx =
      (Polynomial.eval φN (Polynomial.derivative q) * W).coeff
        (Finsupp.equivFunOnFinite.symm μ) := by
    rw [hsplit, MvPolynomial.coeff_add, hz3 idx (by show idx (Fin.last n) < 1; rw [hidxl]; norm_num),
      zero_add, ftIota_apply, ftRename_coeff, if_pos hidxl, hfun]
  have hstep4 : (Polynomial.eval φN (Polynomial.derivative q) * W).coeff
      (Finsupp.equivFunOnFinite.symm μ) =
      (Sg * W).coeff (Finsupp.equivFunOnFinite.symm μ) := by
    have hz4 := ftOrd_mul ftTotal_add h3 (ftOrd_bot ftTotal W)
    rw [add_zero] at hz4
    have htot : ftTotal (Finsupp.equivFunOnFinite.symm μ) < K := by
      unfold ftTotal
      simpa using hμ
    have h4 := hz4 _ htot
    rw [sub_mul, ftCoeff_sub, sub_eq_zero] at h4
    exact h4
  rw [step1, step2, hGD, step3, hstep4]

/- Proof sketch (formal; `08-mixed.tex:875–882`). Write `Q(X, v) = ∑ q_{κ, j} X^κ v^j` for `mixedStateTaylorPolynomial S F N`,
`q_{κ, j} = F_κ^{(j)}(0) / j!`, `N = m + |μ|`, and `P = P_< + t_m u^m` for the fiber polynomial (`u` the last variable), `P_<` the
fiber polynomial of the fibers below `m` (its `u⁰` part is `φ`). Then `P^j = P_<^j + j P_<^{j-1} t_m u^m + (terms of u-degree ≥ 2m)`.
At last exponent `m ≥ 1`: the first part gives the composition with the lower fibers; in the second, only the `u⁰` part `φ^{j-1}` of
`P_<^{j-1}` contributes, giving `∑_κ X^κ (∑_j j q_{κ, j} φ^{j-1}) t_m`; since `j q_{κ, j} = (F_κ')^{(j-1)}(0)/(j-1)!`
(`iteratedDeriv_succ'`), this is the product of the state composition of `F'` with `t_m`; terms of `u`-degree `≥ 2m > m` do not
contribute. Truncation degrees agree because every index involved has degree at most `m + |μ|`. It may be convenient to pass to power
series with `mixedFiberComposition_eq_cf` (`Hilbert16.MixedLayers.Pending.FiberCompositionSeries`) and
`mixedStateComposition_eq_cf` (`Hilbert16.MixedLayers.Pending.CompositionSeries`). -/
/-- At fiber order `m ≥ 1` the fiber composition is the composition with the lower fibers plus the product of the state
derivative composed with the graph and the top fiber. -/
theorem mixedFiberComposition_top (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ)
    (hφ0 : φ 0 = 0) (t : ℕ → MixedFastIndex S → ℂ) {m : ℕ} (hm : 1 ≤ m) (μ : MixedFastIndex S) :
    mixedFiberComposition S F φ t m μ =
      mixedFiberComposition S F φ (fun k ν => if k < m then t k ν else 0) m μ +
        mixedCoefficientProduct (mixedStateComposition S (fun κ v => deriv (F κ) v) φ) (t m) μ := by
  classical
  have hL : ∀ t' : ℕ → MixedFastIndex S → ℂ,
      mixedFiberComposition S F φ t' m μ =
        ((Polynomial.map (ftIota (S.left.count + S.right.count))
            (ftQ S F (m + additiveFastDegree μ))).eval
          (mixedFiberPolynomial S φ t' (m + additiveFastDegree μ))).coeff
          (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))) := by
    intro t'
    have hg : ∀ k : Fin (S.left.count + S.right.count),
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then
            (MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ :
              MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ)
          else mixedFiberPolynomial S φ t' (m + additiveFastDegree μ)) (Fin.castSucc k) =
          ftIota (S.left.count + S.right.count) (MvPolynomial.X k) := by
      intro k
      simp [ftIota_apply, Fin.ext_iff]
    have hl : (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then
            (MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ :
              MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ)
          else mixedFiberPolynomial S φ t' (m + additiveFastDegree μ)) (Fin.last _) =
          mixedFiberPolynomial S φ t' (m + additiveFastDegree μ) := by
      simp
    have key := ftComp_eval (B := MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ)
      MvPolynomial.C (ftIota (S.left.count + S.right.count)) (fun r => ftIota_C _ r)
      (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then
          (MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ :
            MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℂ)
        else mixedFiberPolynomial S φ t' (m + additiveFastDegree μ))
      (mixedFiberPolynomial S φ t' (m + additiveFastDegree μ)) hg hl
      (mixedStateTaylorPolynomial S F (m + additiveFastDegree μ))
    unfold mixedFiberComposition
    dsimp only
    rw [key]
    rfl
  rw [hL t, hL (fun k ν => if k < m then t k ν else 0)]
  show _ = _ + (finiteFastPolynomial (additiveFastDegree μ)
      (mixedStateComposition S (fun κ v => deriv (F κ) v) φ) *
        finiteFastPolynomial (additiveFastDegree μ) (t m)).coeff
          (Finsupp.equivFunOnFinite.symm μ)
  exact ftCore (K := additiveFastDegree μ + 1) hm _ _ _ _ _ _ μ
    (by unfold additiveFastDegree; omega)
    (ftFiber_top_order S φ t hm _) (ftFiber_bottom S φ t m _)
    (ftState_order S F φ hφ0 _ _ (by unfold additiveFastDegree; omega))

end Hilbert16.MixedLayers
