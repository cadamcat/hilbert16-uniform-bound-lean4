import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
/-! # The ring composition coefficient of a degree uses only lower coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma ringFastPolynomial_coeff_of_degree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (e : Fin n → ℕ)
    (he : additiveFastDegree e ≤ N) :
    (ringFastPolynomial N c).coeff (Finsupp.equivFunOnFinite.symm e) = c e := by
  classical
  unfold ringFastPolynomial
  let v : Fin n → Fin (N + 1) := fun i => ⟨e i, by
    have hi : e i ≤ additiveFastDegree e := by
      dsimp [additiveFastDegree]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩
  have hv : v ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun w => (∑ i, (w i).val) ≤ N) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [v, additiveFastDegree] using he
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_filter]
  let f : (Fin n → Fin (N + 1)) → R := fun w =>
      if (∑ i, (w i).val) ≤ N then
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (fun i => (w i).val)) (c (fun i => (w i).val))).coeff
          (Finsupp.equivFunOnFinite.symm e)
      else 0
  change (Finset.univ.sum f) = c e
  have hsum : Finset.univ.sum f = f v := by
    refine Finset.sum_eq_single v ?_ ?_
    · intro w hw hne
      by_cases hbound : (∑ i, (w i).val) ≤ N
      · have hidx : Finsupp.equivFunOnFinite.symm (fun i => (w i).val) ≠
          Finsupp.equivFunOnFinite.symm e := by
          intro heq
          apply hne
          funext i
          apply Fin.ext
          have hvectors := congrArg Finsupp.equivFunOnFinite heq
          have := congrArg (fun g => g i) hvectors
          simpa [v] using this
        simp [f, hbound, MvPolynomial.coeff_monomial, hidx]
      · simp only [f, if_neg hbound]
    · intro hnot
      exact (hnot (Finset.mem_univ v)).elim
  rw [hsum]
  have hvval : (fun i => (v i).val) = e := by
    funext i
    simp [v]
  have hbound : (∑ i, e i) ≤ N := by simpa [additiveFastDegree] using he
  have hidx : Finsupp.equivFunOnFinite.symm (fun i => (v i).val) =
      Finsupp.equivFunOnFinite.symm e := congrArg Finsupp.equivFunOnFinite.symm hvval
  simp [f, hbound, hvval, hidx]

private def ringCompositionEval {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin (n + 1) =>
      if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T) P

private lemma ringCompositionEval_constantCoeff {R : Type*} [CommRing R] {n : ℕ}
    (T : MvPolynomial (Fin n) R) (hT : T.coeff 0 = 0)
    (P : MvPolynomial (Fin (n + 1)) R) :
    (ringCompositionEval T P).coeff 0 = P.coeff 0 := by
  rw [← MvPolynomial.constantCoeff_eq (ringCompositionEval T P),
    ← MvPolynomial.constantCoeff_eq P]
  unfold ringCompositionEval
  rw [MvPolynomial.map_eval₂Hom]
  have hg : (fun i : Fin (n + 1) =>
      MvPolynomial.constantCoeff
        (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)) =
      (0 : Fin (n + 1) → R) := by
    funext i
    by_cases hi : i.val < n
    · simp [hi]
    · simp [hi, MvPolynomial.constantCoeff_eq, hT]
  rw [MvPolynomial.constantCoeff_comp_C, hg, MvPolynomial.eval₂Hom_zero_apply]
  rfl

private def lastFastExponent (n : ℕ) : (Fin (n + 1) →₀ ℕ) :=
  Finsupp.single (Fin.last n) 1

private lemma coeff_mul_last_variable {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) :
    (P * MvPolynomial.X i).coeff (lastFastExponent n) =
      if i = Fin.last n then P.coeff 0 else 0 := by
  classical
  by_cases hi : i = Fin.last n
  · subst i
    simp [lastFastExponent, MvPolynomial.coeff_mul_X']
  · simp [lastFastExponent, MvPolynomial.coeff_mul_X', hi]

private lemma coeff_mul_last_variable_eq {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    (P * MvPolynomial.X (Fin.last n)).coeff (lastFastExponent n) = P.coeff 0 := by
  rw [coeff_mul_last_variable]
  simp

private lemma compositionQuotient_constantCoeff {R : Type*} [CommRing R] {n : ℕ}
    (T T' Q : MvPolynomial (Fin n) R) (hT : T.coeff 0 = 0) (hT' : T'.coeff 0 = 0)
    (P : MvPolynomial (Fin (n + 1)) R) :
    (Q * T + ringCompositionEval T' P).coeff 0 =
      (P * MvPolynomial.X (Fin.last n)).coeff (lastFastExponent n) := by
  have hTcc : MvPolynomial.constantCoeff T = 0 := by
    simpa [MvPolynomial.constantCoeff_eq] using hT
  have hBcc : MvPolynomial.constantCoeff (ringCompositionEval T' P) = P.coeff 0 := by
    simpa [MvPolynomial.constantCoeff_eq] using ringCompositionEval_constantCoeff T' hT' P
  rw [← MvPolynomial.constantCoeff_eq (Q * T + ringCompositionEval T' P),
    map_add, map_mul, hTcc, hBcc, coeff_mul_last_variable_eq P]
  simp

private theorem ringCompositionEval_sub {R : Type*} [CommRing R] {n : ℕ}
    (T T' : MvPolynomial (Fin n) R) (hT : T.coeff 0 = 0) (hT' : T'.coeff 0 = 0)
    (P : MvPolynomial (Fin (n + 1)) R) :
    ∃ Q : MvPolynomial (Fin n) R,
      ringCompositionEval T P - ringCompositionEval T' P = (T - T') * Q ∧
        Q.coeff 0 = P.coeff (lastFastExponent n) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      refine ⟨0, by simp [ringCompositionEval], ?_⟩
      have hz : (0 : Fin (n + 1) →₀ ℕ) ≠ lastFastExponent n := by
        intro hz
        have := congrArg (fun d => d (Fin.last n)) hz
        simp [lastFastExponent] at this
      have hc : (MvPolynomial.C a : MvPolynomial (Fin (n + 1)) R).coeff
          (lastFastExponent n) = 0 := by
        rw [MvPolynomial.coeff_C]
        simp [hz]
      exact hc.symm
  | add P₁ P₂ h₁ h₂ =>
      rcases h₁ with ⟨Q₁, hQ₁, hQ₁₀⟩
      rcases h₂ with ⟨Q₂, hQ₂, hQ₂₀⟩
      have haddT : ringCompositionEval T (P₁ + P₂) =
          ringCompositionEval T P₁ + ringCompositionEval T P₂ := by
        simp [ringCompositionEval]
      have haddT' : ringCompositionEval T' (P₁ + P₂) =
          ringCompositionEval T' P₁ + ringCompositionEval T' P₂ := by
        simp [ringCompositionEval]
      refine ⟨Q₁ + Q₂, ?_, ?_⟩
      · rw [haddT, haddT']
        calc
          _ = (ringCompositionEval T P₁ - ringCompositionEval T' P₁) +
              (ringCompositionEval T P₂ - ringCompositionEval T' P₂) := by ring
          _ = (T - T') * (Q₁ + Q₂) := by rw [hQ₁, hQ₂]; ring
      · simp [MvPolynomial.coeff_add, hQ₁₀, hQ₂₀]
  | mul_X P i hP =>
      rcases hP with ⟨Q, hQ, hQ₀⟩
      by_cases hi : i.val < n
      · let k : Fin n := ⟨i.val, hi⟩
        have hne : i ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        have hXT : ringCompositionEval T (MvPolynomial.X i) = MvPolynomial.X k := by
          simp [ringCompositionEval, hi, k]
        have hXT' : ringCompositionEval T' (MvPolynomial.X i) = MvPolynomial.X k := by
          simp [ringCompositionEval, hi, k]
        have hmulT : ringCompositionEval T (P * MvPolynomial.X i) =
            ringCompositionEval T P * ringCompositionEval T (MvPolynomial.X i) := by
          simp [ringCompositionEval]
        have hmulT' : ringCompositionEval T' (P * MvPolynomial.X i) =
            ringCompositionEval T' P * ringCompositionEval T' (MvPolynomial.X i) := by
          simp [ringCompositionEval]
        refine ⟨Q * MvPolynomial.X k, ?_, ?_⟩
        · rw [hmulT, hmulT', hXT, hXT']
          calc
            _ = (ringCompositionEval T P - ringCompositionEval T' P) *
                MvPolynomial.X k := by ring
            _ = (T - T') * (Q * MvPolynomial.X k) := by rw [hQ]; ring
        · have hleft : (Q * MvPolynomial.X k).coeff (0 : Fin n →₀ ℕ) = 0 := by
            rw [← MvPolynomial.constantCoeff_eq, map_mul]
            simp
          have hright : (P * MvPolynomial.X i).coeff (lastFastExponent n) = 0 := by
            simpa [hne] using coeff_mul_last_variable P i
          exact hleft.trans hright.symm
      · have hiLast : i = Fin.last n := by
          apply Fin.ext
          change i.val = n
          omega
        subst i
        refine ⟨Q * T + ringCompositionEval T' P, ?_, ?_⟩
        · have hmulT : ringCompositionEval T (P * MvPolynomial.X (Fin.last n)) =
              ringCompositionEval T P * T := by
            simp [ringCompositionEval]
          have hmulT' : ringCompositionEval T' (P * MvPolynomial.X (Fin.last n)) =
              ringCompositionEval T' P * T' := by
            simp [ringCompositionEval]
          rw [hmulT, hmulT']
          calc
            _ = (ringCompositionEval T P - ringCompositionEval T' P) * T +
                ringCompositionEval T' P * (T - T') := by ring
            _ = (T - T') * (Q * T + ringCompositionEval T' P) := by
              rw [hQ]
              ring
        · exact compositionQuotient_constantCoeff T T' Q hT hT' P

private def ringFastDegreeFinsupp {n : ℕ} (d : Fin n →₀ ℕ) : ℕ :=
  additiveFastDegree (Finsupp.equivFunOnFinite d)

private lemma ringFastDegreeFinsupp_add {n : ℕ} (d e : Fin n →₀ ℕ) :
    ringFastDegreeFinsupp (d + e) = ringFastDegreeFinsupp d + ringFastDegreeFinsupp e := by
  simp [ringFastDegreeFinsupp, additiveFastDegree, Finset.sum_add_distrib]

private lemma ringFastDegreeFinsupp_apply_le {n : ℕ} (d : Fin n →₀ ℕ) (i : Fin n) :
    d i ≤ ringFastDegreeFinsupp d := by
  unfold ringFastDegreeFinsupp additiveFastDegree
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma ringFastDegreeFinsupp_eq_zero {n : ℕ} (d : Fin n →₀ ℕ)
    (hd : ringFastDegreeFinsupp d = 0) : d = 0 := by
  classical
  apply Finsupp.ext
  intro i
  have hi : d i ≤ 0 := by
    simpa [hd] using ringFastDegreeFinsupp_apply_le d i
  change d i = 0
  omega

private lemma ringFastPolynomial_totalDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) :
    (ringFastPolynomial N c).totalDegree ≤ N := by
  classical
  unfold ringFastPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  have hdeg : (∑ i, (a i).val) ≤ N := (Finset.mem_filter.mp ha).2
  calc
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
      (fun i => (a i).val)) (c (fun i => (a i).val))).totalDegree ≤
        (Finsupp.equivFunOnFinite.symm (fun i => (a i).val)).sum fun _ x => x :=
      MvPolynomial.totalDegree_monomial_le _ _
    _ = ∑ i, (a i).val := by rw [Finsupp.equivFunOnFinite_symm_sum]
    _ ≤ N := hdeg

private lemma coeff_mul_zero_of_degree {R : Type*} [CommRing R] {n : ℕ}
    (N : ℕ) (m : Fin n →₀ ℕ) (hm : ringFastDegreeFinsupp m = N)
    (D Q : MvPolynomial (Fin n) R)
    (hD : ∀ e, ringFastDegreeFinsupp e < N → D.coeff e = 0)
    (hQ : Q.coeff 0 = 0) : (D * Q).coeff m = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hdegree := calc
      ringFastDegreeFinsupp x.1 + ringFastDegreeFinsupp x.2 =
          ringFastDegreeFinsupp (x.1 + x.2) := (ringFastDegreeFinsupp_add _ _).symm
      _ = N := by rw [hsum, hm]
  by_cases hlt : ringFastDegreeFinsupp x.1 < N
  · simp [hD x.1 hlt]
  · have hx2deg : ringFastDegreeFinsupp x.2 = 0 := by omega
    have hx2 : x.2 = 0 := ringFastDegreeFinsupp_eq_zero x.2 hx2deg
    simp [hx2, hQ]

/- Proof sketch. As for the complex composition coefficient (`additiveBCompositionCoefficient_congr`,
`Pending/CompositionCongr.lean`), over any commutative ring. Let `N := additiveFastDegree μ`; expand
`F = ∑_{|α| ≤ N} F_α Y^α` and substitute the last variable by `T = ∑_{|ν| ≤ N} t_ν Y^ν` (constant
term `t 0 = 0`). A monomial `F_α Y_fast^{α_f} T^{α_last}` contributes to the coefficient of `Y^μ`
products `F_α t_{ν₁} ⋯ t_{ν_k}` with `α_f + ν₁ + ⋯ + ν_k = μ`, every `|νⱼ| ≥ 1`. If some
`|νⱼ| ≥ N` then `α_f = 0`, `k = 1`, and `F_α = 0` by `hpure`; otherwise all `|νⱼ| < N` and `hlow`
applies. Formally: split `T = T_low + T_top` by degree and show that `T_top` only meets the
pure-last coefficients of degree one (`MvPolynomial.coeff_mul`, degree count). -/
/-- The composed coefficient of `μ`, over any commutative ring, depends only on the
coefficients of smaller total degree, when the substituted series has no constant term and
the pure last-variable coefficients of the outer polynomial vanish.
Source: `06-additive.tex:252–256,268–272,475–493`. -/
theorem ringCompositionCoefficient_congr {R : Type*} [CommRing R] {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → R) (t t' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (hpure : ∀ α : Fin (n + 1) → ℕ, (∀ i : Fin n, α (Fin.castAdd 1 i) = 0) → F α = 0)
    (h0 : t 0 = 0) (h0' : t' 0 = 0)
    (hlow : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → t ν = t' ν) :
    ringCompositionCoefficient F t μ = ringCompositionCoefficient F t' μ := by
  let N := additiveFastDegree μ
  let P := ringFastPolynomial N F
  let T := ringFastPolynomial N t
  let T' := ringFastPolynomial N t'
  let m := Finsupp.equivFunOnFinite.symm μ
  change (ringCompositionEval T P).coeff m = (ringCompositionEval T' P).coeff m
  have hT0 : T.coeff 0 = 0 := by
    have hz : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) =
        (0 : Fin n →₀ ℕ) := by
      ext i
      simp
    have hc : T.coeff 0 = t 0 := by
      have hc' := ringFastPolynomial_coeff_of_degree_le N t (0 : Fin n → ℕ)
        (by simp [additiveFastDegree])
      rw [hz] at hc'
      simpa [T] using hc'
    rw [hc]
    exact h0
  have hT'0 : T'.coeff 0 = 0 := by
    have hz : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) =
        (0 : Fin n →₀ ℕ) := by
      ext i
      simp
    have hc : T'.coeff 0 = t' 0 := by
      have hc' := ringFastPolynomial_coeff_of_degree_le N t' (0 : Fin n → ℕ)
        (by simp [additiveFastDegree])
      rw [hz] at hc'
      simpa [T'] using hc'
    rw [hc]
    exact h0'
  have hDlow : ∀ e, ringFastDegreeFinsupp e < N → (T - T').coeff e = 0 := by
    intro e he
    have heT : T.coeff e = t (Finsupp.equivFunOnFinite e) := by
      simpa [T, ringFastDegreeFinsupp] using
        (ringFastPolynomial_coeff_of_degree_le N t
          (Finsupp.equivFunOnFinite e) (Nat.le_of_lt he))
    have heT' : T'.coeff e = t' (Finsupp.equivFunOnFinite e) := by
      simpa [T', ringFastDegreeFinsupp] using
        (ringFastPolynomial_coeff_of_degree_le N t'
          (Finsupp.equivFunOnFinite e) (Nat.le_of_lt he))
    have hlow' : t (Finsupp.equivFunOnFinite e) =
        t' (Finsupp.equivFunOnFinite e) := by
      apply hlow
      simpa [N, ringFastDegreeFinsupp] using he
    have hsub : (T - T').coeff e = T.coeff e - T'.coeff e := by
      change (MvPolynomial.coeffAddMonoidHom e) (T - T') = _
      rw [map_sub]
      rfl
    rw [hsub, heT, heT', hlow']
    simp
  have hPtop : P.coeff (lastFastExponent n) = 0 := by
    by_cases hN : N = 0
    · have hPdeg := ringFastPolynomial_totalDegree_le N F
      have hsum : ∑ i ∈ (lastFastExponent n).support, lastFastExponent n i = 1 := by
        simp [lastFastExponent]
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [hsum]
      have hPdeg' : P.totalDegree ≤ 0 := by simpa [P, hN] using hPdeg
      omega
    · let α : Fin (n + 1) → ℕ := Finsupp.equivFunOnFinite (lastFastExponent n)
      have hαdegree : additiveFastDegree α = 1 := by
        simp [α, lastFastExponent, additiveFastDegree]
      have hαle : additiveFastDegree α ≤ N := by
        rw [hαdegree]
        omega
      have hαpure : ∀ i : Fin n, α (Fin.castAdd 1 i) = 0 := by
        intro i
        change (Finsupp.single (Fin.last n) 1) (Fin.castAdd 1 i) = 0
        have hne : Fin.castAdd 1 i ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [Finsupp.single_apply, hne]
      have hc := ringFastPolynomial_coeff_of_degree_le N F α hαle
      calc
        P.coeff (lastFastExponent n) = F α := by simpa [P, α] using hc
        _ = 0 := hpure α hαpure
  rcases ringCompositionEval_sub T T' hT0 hT'0 P with ⟨Q, hcomp, hQ⟩
  have hQ0 : Q.coeff 0 = 0 := by rw [hQ]; exact hPtop
  have hm : ringFastDegreeFinsupp m = N := by
    simp [m, N, ringFastDegreeFinsupp]
  have hprod : ((T - T') * Q).coeff m = 0 :=
    coeff_mul_zero_of_degree N m hm (T - T') Q hDlow hQ0
  have hcoeff : (ringCompositionEval T P).coeff m -
      (ringCompositionEval T' P).coeff m = 0 := by
    have hsub : (ringCompositionEval T P - ringCompositionEval T' P).coeff m =
        (ringCompositionEval T P).coeff m - (ringCompositionEval T' P).coeff m := by
      change (MvPolynomial.coeffAddMonoidHom m)
        (ringCompositionEval T P - ringCompositionEval T' P) = _
      rw [map_sub]
      rfl
    rw [← hsub, hcomp, hprod]
  apply sub_eq_zero.mp hcoeff

end Hilbert16.AdditiveB
