import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.Pending.FormalCompositionCongr
import Hilbert16.AdditiveB.Pending.FormalConvolutionCongr
import Hilbert16.AdditiveB.Pending.FormalSupport
import Hilbert16.AdditiveB.Pending.FormalTaylorPure
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal residual coefficients solve their recursion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `c := residualFormalCoeffs S` and `c₀ := residualFormalInner S j
(residualFormalOuter S j) |μ|` (the array just before the step that defines `(μ, j)`).
(1) Unfolding: `c kind μ j x = residualFormalNext S c₀ kind μ j x` (the inner steps `N < |μ|`
leave `(·, μ, j)` alone, the step `N = |μ|` writes it, later steps of order `j` do not touch it).
(2) Agreement of the arrays, as functions: `c₀ kind ν i = c kind ν i` whenever `i < j`, or `i = j`
and `|ν| < |μ|` (both read the value written at the step of `(ν, i)`; induction on the outer and
inner stages). In particular `c₀ true μ (j - 1) = c true μ (j - 1)`, so the Euler term agrees.
(3) Constant terms: `c₀ true 0 i = 0 = c true 0 i` and `c₀ false 0 i = 0 = c false 0 i` for `i ≤ j`
(`additiveImbalance S 0 = 0`, `additiveLeftCharge S 0 = 0`; `residualFormalCoeffs_support`; the
step of `(·, 0, j)` precedes the one of `(μ, j)` when `μ ≠ 0`; for `μ = 0` nothing is read).
(4) Composition: `ringCompositionCoefficient_congr` with `R = Polynomial ℂ`,
`F α = C (residualFormalTaylor S x α)` (pure coefficients vanish: `residualFormalTaylor_pure`, `hx`),
`t ν = formalSlowPolynomial (fun i => c₀ true ν i x) j` vs the same for `c`.
(5) Drift: `ringConvolutionCoefficient_congr` (state derivatives of the zero function vanish).
Hence `residualFormalNext S c₀ kind μ j x = residualFormalNext S c kind μ j x`. -/

/-! ## How the staged recursion writes a single coefficient -/

private lemma residualFormalStep_apply_of_ne {S : AdditiveBSpec} {j N : ℕ}
    {c : AdditiveBFormalArray S} {kind : Bool} {μ : AdditiveFastIndex S} {i : ℕ}
    {x : AdditiveBSlowArguments S} (h : i ≠ j) :
    residualFormalStep S j N c kind μ i x = c kind μ i x := by
  simp [residualFormalStep, h]

private lemma residualFormalStep_apply_self {S : AdditiveBSpec} {j N : ℕ}
    {c : AdditiveBFormalArray S} {kind : Bool} {μ : AdditiveFastIndex S}
    {x : AdditiveBSlowArguments S} (h : additiveFastDegree μ = N) :
    residualFormalStep S j N c kind μ j x = residualFormalNext S c kind μ j x := by
  simp [residualFormalStep, h]

private lemma residualFormalStep_apply_self_of_ne {S : AdditiveBSpec} {j N : ℕ}
    {c : AdditiveBFormalArray S} {kind : Bool} {μ : AdditiveFastIndex S}
    {x : AdditiveBSlowArguments S} (h : additiveFastDegree μ ≠ N) :
    residualFormalStep S j N c kind μ j x = c kind μ j x := by
  simp [residualFormalStep, h]

private lemma residualFormalInner_apply_of_ne {S : AdditiveBSpec} {j N : ℕ}
    {c : AdditiveBFormalArray S} {kind : Bool} {μ : AdditiveFastIndex S} {i : ℕ}
    {x : AdditiveBSlowArguments S} (h : i ≠ j) :
    residualFormalInner S j c N kind μ i x = c kind μ i x := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [show residualFormalInner S j c (N + 1) =
        residualFormalStep S j N (residualFormalInner S j c N) from rfl]
      rw [residualFormalStep_apply_of_ne (j := j) h, ih]

private lemma residualFormalInner_apply_self {S : AdditiveBSpec} {j N : ℕ}
    {c : AdditiveBFormalArray S} {kind : Bool} {μ : AdditiveFastIndex S}
    {x : AdditiveBSlowArguments S} :
    residualFormalInner S j c N kind μ j x =
      if additiveFastDegree μ < N then
        residualFormalNext S (residualFormalInner S j c (additiveFastDegree μ)) kind μ j x
      else c kind μ j x := by
  induction N with
  | zero =>
      rw [show residualFormalInner S j c 0 = c from rfl]
      exact (if_neg (by omega)).symm
  | succ N ih =>
      rw [show residualFormalInner S j c (N + 1) =
        residualFormalStep S j N (residualFormalInner S j c N) from rfl]
      by_cases hd : additiveFastDegree μ = N
      · rw [residualFormalStep_apply_self (j := j) hd, if_pos (by omega), hd]
      · rw [residualFormalStep_apply_self_of_ne (j := j) hd, ih]
        by_cases hlt : additiveFastDegree μ < N
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]

private lemma residualFormalOuter_apply_of_lt {S : AdditiveBSpec} {kind : Bool}
    {μ : AdditiveFastIndex S} {x : AdditiveBSlowArguments S} :
    ∀ {j i : ℕ}, i < j →
      residualFormalOuter S j kind μ i x =
        residualFormalNext S
          (residualFormalInner S i (residualFormalOuter S i) (additiveFastDegree μ)) kind μ i x := by
  intro j
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
      intro i hi
      rw [show residualFormalOuter S (j + 1) kind μ i x =
        residualFormalInner S j (residualFormalOuter S j)
          (additiveFastDegree μ + 1) kind μ i x from rfl]
      by_cases hij : i = j
      · subst hij
        rw [residualFormalInner_apply_self, if_pos (by omega)]
      · have hlt : i < j := by omega
        rw [residualFormalInner_apply_of_ne (j := j) hij]
        exact ih hlt

private lemma residualFormalOuter_apply_of_le {S : AdditiveBSpec} {kind : Bool}
    {μ : AdditiveFastIndex S} {x : AdditiveBSlowArguments S} :
    ∀ {j i : ℕ}, j ≤ i → residualFormalOuter S j kind μ i x = 0 := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
      intro i hi
      rw [show residualFormalOuter S (j + 1) kind μ i x =
        residualFormalInner S j (residualFormalOuter S j)
          (additiveFastDegree μ + 1) kind μ i x from rfl]
      have hne : i ≠ j := by omega
      rw [residualFormalInner_apply_of_ne (j := j) hne]
      exact ih (by omega)

/-- The coefficient read off the staged recursion at `(μ, j)` is the last value written there. -/
private lemma residualFormalCoeffs_apply {S : AdditiveBSpec} {kind : Bool}
    {μ : AdditiveFastIndex S} {j : ℕ} {x : AdditiveBSlowArguments S} :
    residualFormalCoeffs S kind μ j x =
      residualFormalNext S
        (residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ)) kind μ j x :=
  residualFormalOuter_apply_of_lt (S := S) (kind := kind) (μ := μ) (x := x)
    (Nat.lt_succ_self j)

/-! ## Composition and convolution only read lower coefficients -/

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

/- The composed coefficient at `μ`, over any commutative ring, depends only on coefficients of
smaller total degree, provided the substituted series has no constant term and the pure
last-variable coefficient of degree one of the outer polynomial vanishes. -/
private theorem ringCompositionCoefficient_congr_last {R : Type*} [CommRing R] {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → R) (t t' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (hpure : F (Finsupp.equivFunOnFinite (lastFastExponent n)) = 0)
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
    · calc
        P.coeff (lastFastExponent n) = F (Finsupp.equivFunOnFinite (lastFastExponent n)) := by
          have hαle : additiveFastDegree (Finsupp.equivFunOnFinite (lastFastExponent n)) ≤ N := by
            have hαdegree : additiveFastDegree (Finsupp.equivFunOnFinite (lastFastExponent n)) = 1 := by
              simp [lastFastExponent, additiveFastDegree]
            omega
          simpa [P] using ringFastPolynomial_coeff_of_degree_le N F
            (Finsupp.equivFunOnFinite (lastFastExponent n)) hαle
        _ = 0 := hpure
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

private lemma ringFastPolynomial_coeff_of_finsupp {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (d : Fin n →₀ ℕ)
    (hd : ringFastDegreeFinsupp d ≤ N) :
    (ringFastPolynomial N c).coeff d = c (Finsupp.equivFunOnFinite d) := by
  have h : Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite d) = d :=
    Equiv.symm_apply_apply _ _
  rw [← h]
  exact ringFastPolynomial_coeff_of_degree_le N c _ (by simpa [ringFastDegreeFinsupp] using hd)

private lemma convolution_left_congr {R : Type*} [CommRing R] {n : ℕ}
    (p p' q : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (hq0 : q 0 = 0)
    (hlow : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → p ν = p' ν) :
    ringConvolutionCoefficient p q μ = ringConvolutionCoefficient p' q μ := by
  classical
  unfold ringConvolutionCoefficient
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hsum : x.1 + x.2 = Finsupp.equivFunOnFinite.symm μ := Finset.mem_antidiagonal.mp hx
  have hdeg : ringFastDegreeFinsupp x.1 + ringFastDegreeFinsupp x.2 = additiveFastDegree μ := by
    rw [← ringFastDegreeFinsupp_add, hsum, ringFastDegreeFinsupp, Equiv.apply_symm_apply]
  by_cases hlt : ringFastDegreeFinsupp x.1 < additiveFastDegree μ
  · have h1 : (ringFastPolynomial (additiveFastDegree μ) p).coeff x.1 =
        p (Finsupp.equivFunOnFinite x.1) := by
      exact ringFastPolynomial_coeff_of_finsupp _ _ _ (by omega)
    have h2 : (ringFastPolynomial (additiveFastDegree μ) p').coeff x.1 =
        p' (Finsupp.equivFunOnFinite x.1) := by
      exact ringFastPolynomial_coeff_of_finsupp _ _ _ (by omega)
    rw [h1, h2]
    have hlow' : p (Finsupp.equivFunOnFinite x.1) = p' (Finsupp.equivFunOnFinite x.1) :=
      hlow _ (by simpa [ringFastDegreeFinsupp] using hlt)
    rw [hlow']
  · have hx2deg : ringFastDegreeFinsupp x.2 = 0 := by omega
    have hx2 : x.2 = 0 := ringFastDegreeFinsupp_eq_zero x.2 hx2deg
    have hq : (ringFastPolynomial (additiveFastDegree μ) q).coeff x.2 = 0 := by
      rw [hx2]
      have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = (0 : Fin n →₀ ℕ) := by
        ext i
        simp
      rw [← h0, ringFastPolynomial_coeff_of_degree_le _ _ _ (by simp [additiveFastDegree])]
      exact hq0
    rw [hq]
    simp

private lemma convolution_right_congr {R : Type*} [CommRing R] {n : ℕ}
    (p q q' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (hp0 : p 0 = 0)
    (hlow : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → q ν = q' ν) :
    ringConvolutionCoefficient p q μ = ringConvolutionCoefficient p q' μ := by
  classical
  unfold ringConvolutionCoefficient
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hsum : x.1 + x.2 = Finsupp.equivFunOnFinite.symm μ := Finset.mem_antidiagonal.mp hx
  have hdeg : ringFastDegreeFinsupp x.1 + ringFastDegreeFinsupp x.2 = additiveFastDegree μ := by
    rw [← ringFastDegreeFinsupp_add, hsum, ringFastDegreeFinsupp, Equiv.apply_symm_apply]
  by_cases hlt : ringFastDegreeFinsupp x.2 < additiveFastDegree μ
  · have h1 : (ringFastPolynomial (additiveFastDegree μ) q).coeff x.2 =
        q (Finsupp.equivFunOnFinite x.2) := by
      exact ringFastPolynomial_coeff_of_finsupp _ _ _ (by omega)
    have h2 : (ringFastPolynomial (additiveFastDegree μ) q').coeff x.2 =
        q' (Finsupp.equivFunOnFinite x.2) := by
      exact ringFastPolynomial_coeff_of_finsupp _ _ _ (by omega)
    rw [h1, h2]
    have hlow' : q (Finsupp.equivFunOnFinite x.2) = q' (Finsupp.equivFunOnFinite x.2) :=
      hlow _ (by simpa [ringFastDegreeFinsupp] using hlt)
    rw [hlow']
  · have hx1deg : ringFastDegreeFinsupp x.1 = 0 := by omega
    have hx1 : x.1 = 0 := ringFastDegreeFinsupp_eq_zero x.1 hx1deg
    have hp : (ringFastPolynomial (additiveFastDegree μ) p).coeff x.1 = 0 := by
      rw [hx1]
      have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = (0 : Fin n →₀ ℕ) := by
        ext i
        simp
      rw [← h0, ringFastPolynomial_coeff_of_degree_le _ _ _ (by simp [additiveFastDegree])]
      exact hp0
    rw [hp]
    simp

theorem ringConvolutionCoefficient_congr_low {R : Type*} [CommRing R] {n : ℕ}
    (a a' b b' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (ha0 : a 0 = 0) (ha0' : a' 0 = 0) (hb0 : b 0 = 0) (hb0' : b' 0 = 0)
    (hlowa : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → a ν = a' ν)
    (hlowb : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → b ν = b' ν) :
    ringConvolutionCoefficient a b μ = ringConvolutionCoefficient a' b' μ := by
  refine (convolution_left_congr a a' b μ hb0 hlowa).trans ?_
  exact convolution_right_congr a' b b' μ ha0' hlowb

/-! ## Pure state coefficients of the field vanish -/

private lemma fderiv_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (n + 1) → ℂ) → ℂ) {Y : Fin (n + 1) → ℂ}
    (hY : Y ∈ U) (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0)
    (hf : ∀ Z, Z ∈ U → (∀ i : Fin n, Z (Fin.castAdd 1 i) = 0) → f Z = 0) :
    fderiv ℂ f Y (Pi.single (Fin.last n) 1) = 0 := by
  by_cases hd : DifferentiableAt ℂ f Y
  · let v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    let line : ℂ → Fin (n + 1) → ℂ := fun s => Y + s • v
    let L : ℂ →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
    have hlineContinuous : Continuous line := by
      have hlineEq : line = fun s => Y + L s := by
        funext s
        simp [line, L, v, ContinuousLinearMap.toSpanSingleton_apply]
      rw [hlineEq]
      exact continuous_const.add L.continuous
    let V : Set ℂ := {s | line s ∈ U}
    have hV : IsOpen V := hU.preimage hlineContinuous
    have hV0 : (0 : ℂ) ∈ V := by
      change line 0 ∈ U
      simpa [line] using hY
    have hlineFast : ∀ s i, line s (Fin.castAdd 1 i) = 0 := by
      intro s i
      have hne : Fin.castAdd 1 i ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [line, v, hfast i, hne]
    have hEq : EqOn (fun s => f (line s)) (fun _ : ℂ => (0 : ℂ)) V := by
      intro s hs
      exact hf (line s) hs (hlineFast s)
    have hderivZero : deriv (fun s => f (line s)) 0 = 0 := by
      rw [← derivWithin_of_isOpen hV hV0]
      rw [derivWithin_congr hEq (hEq hV0)]
      simp
    have hlineHas : HasFDerivAt line L 0 := by
      simpa [line, L, ContinuousLinearMap.toSpanSingleton_apply] using
        (L.hasFDerivAt).const_add Y
    have hd' : HasFDerivAt f (fderiv ℂ f Y) (line 0) := by
      simpa [line] using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun s => f (line s))
        ((fderiv ℂ f Y).comp L) 0 := by
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (g := f) (f := line) (x := (0 : ℂ)) hd' hlineHas)
    have hformula : deriv (fun s => f (line s)) 0 =
        fderiv ℂ f Y (Pi.single (Fin.last n) 1) := by
      rw [deriv, hcomp.fderiv]
      simp [L, v]
    rw [hformula] at hderivZero
    exact hderivZero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private lemma complexProfileJet_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (w : List (Fin (n + 1))) (hw : ∀ i ∈ w, i = Fin.last n)
    (f : (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → f Y = 0)
    {Y : Fin (n + 1) → ℂ} (hY : Y ∈ U)
    (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) :
    complexProfileJet w f Y = 0 := by
  induction w generalizing Y hY hfast with
  | nil =>
      simpa [complexProfileJet] using hf Y hY hfast
  | cons i rest ih =>
      have hi : i = Fin.last n := hw i (by simp)
      subst hi
      simp only [complexProfileJet]
      apply fderiv_last_zero_of_fast_slice U hU (complexProfileJet rest f) hY hfast
      intro Z hZ hZfast
      exact ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hZ hZfast

private theorem analyticAt_finAppend {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m k : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace k}
    {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private lemma append_zero_right {n : ℕ} (X : ComplexSpace n) :
    Fin.append X (0 : Fin 0 → ℂ) = X := by
  rw [show (0 : Fin 0 → ℂ) = Fin.elim0 from Subsingleton.elim _ _, Fin.append_elim0]
  funext i
  simp

section Box

variable {S : AdditiveBSpec}

private lemma mem_fieldBox_profiles {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    ‖formalProfiles S x‖ < S.profileRadius :=
  lt_of_lt_of_le hx.1 (min_le_left _ _)

private lemma mem_fieldBox_state {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    ‖formalState S x - (S.stateCenter : ℂ)‖ < S.stateRadius := by
  have hbox := hx.2
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
    (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
  have hval : ((fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
      (Fin.castAdd S.ordinaryDimension (0 : Fin 1)) =
        formalState S x - (S.stateCenter : ℂ) := by
    simp [formalState, additiveBSlowCenter]
  rw [hval] at hcomp
  exact lt_of_le_of_lt hcomp (lt_of_lt_of_le hbox (min_le_right _ _))

private lemma mem_fieldBox_parameter {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    ‖(fun i : Fin S.ordinaryDimension =>
        x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) -
      complexify S.parameterCenter‖ < S.parameterRadius := by
  have hbox := hx.2
  have hle : ‖(fun i : Fin S.ordinaryDimension =>
        x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) - complexify S.parameterCenter‖ ≤
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
    intro i
    have hcomp := norm_le_pi_norm
      ((fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) (Fin.natAdd 1 i)
    simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hbox (min_le_left _ _))

private lemma mem_fieldBox_profileRestrict {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    ‖(fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))‖ < S.profileRadius := by
  refine lt_of_le_of_lt ?_ (mem_fieldBox_profiles hx)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
  intro i
  exact norm_le_pi_norm (formalProfiles S x) (Fin.castAdd 1 i)

private lemma residualFormalFieldValue_zero {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    residualFormalFieldValue S x (0 : ComplexSpace (S.left.count + S.right.count))
      (formalState S x) = 0 := by
  have hprof := mem_fieldBox_profileRestrict hx
  have hstate := mem_fieldBox_state hx
  have hparam := mem_fieldBox_parameter hx
  unfold residualFormalFieldValue
  exact S.zero_fast (fun i => formalProfiles S x (Fin.castAdd 1 i)) (formalState S x)
    (fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) hprof hstate hparam

private lemma residualFormalTaylor_zero {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    residualFormalTaylor S x 0 = 0 := by
  have hval := residualFormalFieldValue_zero hx
  have hword : (List.finRange (S.left.count + S.right.count + 1)).flatMap
      (fun i => List.replicate ((0 : Fin (S.left.count + S.right.count + 1) → ℕ) i) i) = [] := by
    simp
  unfold residualFormalTaylor
  rw [profileTaylorCoefficient, hword]
  simp only [complexProfileJet, append_zero_right]
  simp only [Pi.zero_apply, add_zero]
  rw [show (∏ i : Fin (S.left.count + S.right.count + 1),
      ((Nat.factorial 0 : ℕ) : ℂ)) = 1 by simp, div_one]
  exact hval

private lemma residualFormalTaylor_single_last {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S) :
    residualFormalTaylor S x (Pi.single (Fin.last (S.left.count + S.right.count)) 1) = 0 := by
  have hprof := mem_fieldBox_profileRestrict hx
  have hstate := mem_fieldBox_state hx
  have hparam := mem_fieldBox_parameter hx
  let Φ : ComplexSpace (S.left.count + S.right.count + 1) →
      ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun Y => Fin.append (Fin.append (Fin.append (Fin.append
      (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
      (fun i : Fin S.left.count => Y (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
      (fun i : Fin S.right.count => Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
      (fun _ : Fin 1 => formalState S x + Y (Fin.last (S.left.count + S.right.count))))
      (fun i : Fin S.ordinaryDimension =>
        x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))
  let f : ComplexSpace (S.left.count + S.right.count + 1) → ℂ := fun Y =>
    residualFormalFieldValue S x (fun i => Y (Fin.castAdd 1 i))
      (formalState S x + Y (Fin.last (S.left.count + S.right.count)))
  have hf_eq : f = S.field.value ∘ Φ := rfl
  let U : Set (ComplexSpace (S.left.count + S.right.count + 1)) :=
    {Y | ‖(fun i : Fin (S.left.count + S.right.count) => Y (Fin.castAdd 1 i))‖ <
        S.profileRadius ∧
      ‖formalState S x + Y (Fin.last (S.left.count + S.right.count)) -
        (S.stateCenter : ℂ)‖ < S.stateRadius}
  have hU : IsOpen U := by
    have h1 : IsOpen {Y : ComplexSpace (S.left.count + S.right.count + 1) |
        ‖(fun i : Fin (S.left.count + S.right.count) => Y (Fin.castAdd 1 i))‖ <
          S.profileRadius} :=
      isOpen_lt (continuous_norm.comp (continuous_pi (fun i => continuous_apply _))) continuous_const
    have h2 : IsOpen {Y : ComplexSpace (S.left.count + S.right.count + 1) |
        ‖formalState S x + Y (Fin.last (S.left.count + S.right.count)) -
          (S.stateCenter : ℂ)‖ < S.stateRadius} :=
      isOpen_lt (continuous_norm.comp ((continuous_const.add
        (continuous_apply (Fin.last (S.left.count + S.right.count)))).sub
        continuous_const)) continuous_const
    exact h1.inter h2
  have h0U : (0 : ComplexSpace (S.left.count + S.right.count + 1)) ∈ U := by
    refine ⟨?_, ?_⟩
    · have hzero : (fun i : Fin (S.left.count + S.right.count) =>
          (0 : ComplexSpace (S.left.count + S.right.count + 1)) (Fin.castAdd 1 i)) = 0 := rfl
      rw [hzero, norm_zero]
      exact S.profileRadius_positive
    · simpa using hstate
  have hfzero : ∀ Z, Z ∈ U →
      (∀ i : Fin (S.left.count + S.right.count), Z (Fin.castAdd 1 i) = 0) → f Z = 0 := by
    intro Z hZ hfast
    have hz : ‖formalState S x + Z (Fin.last (S.left.count + S.right.count)) -
        (S.stateCenter : ℂ)‖ < S.stateRadius := hZ.2
    have hfast' : (fun i : Fin (S.left.count + S.right.count) => Z (Fin.castAdd 1 i)) = 0 :=
      funext hfast
    have hfield : residualFormalFieldValue S x
        (fun i : Fin (S.left.count + S.right.count) => Z (Fin.castAdd 1 i))
        (formalState S x + Z (Fin.last (S.left.count + S.right.count))) = 0 := by
      unfold residualFormalFieldValue
      rw [hfast']
      exact S.zero_fast (fun i => formalProfiles S x (Fin.castAdd 1 i))
        (formalState S x + Z (Fin.last (S.left.count + S.right.count)))
        (fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) hprof hz hparam
    exact hfield
  have hΦ : AnalyticAt ℂ Φ 0 := by
    have hA : AnalyticAt ℂ (fun _ : ComplexSpace (S.left.count + S.right.count + 1) =>
        (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))) 0 := analyticAt_const
    have hB : AnalyticAt ℂ (fun Y : ComplexSpace (S.left.count + S.right.count + 1) =>
        (fun i : Fin S.left.count => Y (Fin.castAdd 1 (Fin.castAdd S.right.count i)))) 0 := by
      apply AnalyticAt.pi
      intro i
      exact (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (S.left.count + S.right.count + 1) => ℂ)
        (Fin.castAdd 1 (Fin.castAdd S.right.count i))).analyticAt 0
    have hC : AnalyticAt ℂ (fun Y : ComplexSpace (S.left.count + S.right.count + 1) =>
        (fun i : Fin S.right.count => Y (Fin.castAdd 1 (Fin.natAdd S.left.count i)))) 0 := by
      apply AnalyticAt.pi
      intro i
      exact (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (S.left.count + S.right.count + 1) => ℂ)
        (Fin.castAdd 1 (Fin.natAdd S.left.count i))).analyticAt 0
    have hD : AnalyticAt ℂ (fun Y : ComplexSpace (S.left.count + S.right.count + 1) =>
        (fun _ : Fin 1 =>
          formalState S x + Y (Fin.last (S.left.count + S.right.count)))) 0 := by
      apply AnalyticAt.pi
      intro _
      exact analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (S.left.count + S.right.count + 1) => ℂ)
        (Fin.last (S.left.count + S.right.count))).analyticAt 0)
    have hE : AnalyticAt ℂ (fun _ : ComplexSpace (S.left.count + S.right.count + 1) =>
        (fun i : Fin S.ordinaryDimension =>
          x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))) 0 := analyticAt_const
    exact analyticAt_finAppend (analyticAt_finAppend (analyticAt_finAppend
      (analyticAt_finAppend hA hB) hC) hD) hE
  have hmem : Φ 0 ∈ S.field.domain := by
    have hE0 : (fun i : Fin S.left.count =>
        (0 : ComplexSpace (S.left.count + S.right.count + 1))
          (Fin.castAdd 1 (Fin.castAdd S.right.count i))) = 0 := rfl
    have hH0 : (fun i : Fin S.right.count =>
        (0 : ComplexSpace (S.left.count + S.right.count + 1))
          (Fin.castAdd 1 (Fin.natAdd S.left.count i))) = 0 := rfl
    have hroom := S.larger_room (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
      (fun i : Fin S.left.count =>
        (0 : ComplexSpace (S.left.count + S.right.count + 1))
          (Fin.castAdd 1 (Fin.castAdd S.right.count i)))
      (fun i : Fin S.right.count =>
        (0 : ComplexSpace (S.left.count + S.right.count + 1))
          (Fin.castAdd 1 (Fin.natAdd S.left.count i)))
      (formalState S x + (0 : ComplexSpace (S.left.count + S.right.count + 1))
        (Fin.last (S.left.count + S.right.count)))
      (fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))
      hprof (by rw [hE0, norm_zero]; exact S.profileRadius_positive)
      (by rw [hH0, norm_zero]; exact S.profileRadius_positive)
      (by simpa using hstate) hparam
    simpa [Φ, hE0, hH0] using hroom
  have hdiff : DifferentiableAt ℂ f 0 := by
    have hcomp : AnalyticAt ℂ (S.field.value ∘ Φ) 0 :=
      AnalyticAt.comp (S.field.analytic _ hmem) hΦ
    simpa [hf_eq] using hcomp.differentiableAt
  have hjet : complexProfileJet
      ((List.finRange (S.left.count + S.right.count + 1)).flatMap
        (fun i => List.replicate
          ((Pi.single (Fin.last (S.left.count + S.right.count)) 1 :
            Fin (S.left.count + S.right.count + 1) → ℕ) i) i)) f 0 = 0 := by
    refine complexProfileJet_last_zero_of_fast_slice U hU _ ?_ f hfzero h0U (by intro i; simp)
    intro i hi
    rcases List.mem_flatMap.mp hi with ⟨j, _, hij⟩
    have hij' : i = j := List.eq_of_mem_replicate hij
    have hpos : (Pi.single (Fin.last (S.left.count + S.right.count)) 1 :
        Fin (S.left.count + S.right.count + 1) → ℕ) j ≠ 0 :=
      (List.mem_replicate.mp hij).1
    have hj : j = Fin.last (S.left.count + S.right.count) := by
      by_contra hne
      refine hpos ?_
      simp [Pi.single_apply, hne]
    exact hij'.trans hj
  have hfun2 : (fun X : ComplexSpace (S.left.count + S.right.count + 1) =>
      (fun y : ComplexSpace (S.left.count + S.right.count + 1 + 0) =>
        residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
          (formalState S x + y (Fin.last (S.left.count + S.right.count))))
        (Fin.append X (0 : Fin 0 → ℂ))) = f := by
    funext X
    rw [append_zero_right]
  unfold residualFormalTaylor
  rw [profileTaylorCoefficient, hfun2, hjet]
  simp

end Box

/-! ## The recursion reads only lower coefficients -/

private theorem residualFormalNext_congr {S : AdditiveBSpec} {c₁ c₂ : AdditiveBFormalArray S}
    {kind : Bool} {μ : AdditiveFastIndex S} {j : ℕ} {x : AdditiveBSlowArguments S}
    (hx : x ∈ residualFormalFieldBox S)
    (h : ∀ (kind' : Bool) (ν : AdditiveFastIndex S) (i : ℕ),
      (i < j ∨ (i = j ∧ additiveFastDegree ν < additiveFastDegree μ)) →
        c₁ kind' ν i = c₂ kind' ν i)
    (hT1 : ∀ i ≤ j, c₁ true 0 i = 0) (hT2 : ∀ i ≤ j, c₂ true 0 i = 0)
    (hF1 : ∀ i ≤ j, c₁ false 0 i = 0) (hF2 : ∀ i ≤ j, c₂ false 0 i = 0) :
    residualFormalNext S c₁ kind μ j x = residualFormalNext S c₂ kind μ j x := by
  have hcomp : residualFormalComposition S c₁ μ j x =
      residualFormalComposition S c₂ μ j x := by
    unfold residualFormalComposition
    refine congrArg (fun P : Polynomial ℂ => P.coeff j) ?_
    refine ringCompositionCoefficient_congr_last
      (F := fun α => Polynomial.C (residualFormalTaylor S x α))
      (t := fun ν => formalSlowPolynomial (fun i => c₁ true ν i x) j)
      (t' := fun ν => formalSlowPolynomial (fun i => c₂ true ν i x) j) (μ := μ) ?_ ?_ ?_ ?_
    · rw [show Finsupp.equivFunOnFinite (lastFastExponent (S.left.count + S.right.count)) =
        Pi.single (Fin.last (S.left.count + S.right.count)) 1 from by
          simp [lastFastExponent, Finsupp.equivFunOnFinite_single]]
      simp [residualFormalTaylor_single_last hx]
    · unfold formalSlowPolynomial
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [hT1 i (by simpa using hi)]
    · unfold formalSlowPolynomial
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [hT2 i (by simpa using hi)]
    · intro ν hν
      unfold formalSlowPolynomial
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rcases Nat.lt_or_ge i j with hij | hij
      · simp [h true ν i (Or.inl hij)]
      · have hij' : i = j := by
          have := Finset.mem_range.mp hi
          omega
        rw [hij']
        simp [h true ν j (Or.inr ⟨rfl, hν⟩)]
  have hdrift : residualFormalDrift S c₁ μ j x = residualFormalDrift S c₂ μ j x := by
    unfold residualFormalDrift
    refine congrArg (fun P : Polynomial ℂ => P.coeff j) ?_
    refine ringConvolutionCoefficient_congr_low
      (a := fun ν => formalSlowPolynomial (fun i => formalStateDeriv S (c₁ true ν i) x) j)
      (a' := fun ν => formalSlowPolynomial (fun i => formalStateDeriv S (c₂ true ν i) x) j)
      (b := fun ν => formalSlowPolynomial (fun i => c₁ false ν i x) j)
      (b' := fun ν => formalSlowPolynomial (fun i => c₂ false ν i x) j) (μ := μ) ?_ ?_ ?_ ?_ ?_ ?_
    · unfold formalSlowPolynomial
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [hT1 i (by simpa using hi), formalStateDeriv]
    · unfold formalSlowPolynomial
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [hT2 i (by simpa using hi), formalStateDeriv]
    · unfold formalSlowPolynomial
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [hF1 i (by simpa using hi)]
    · unfold formalSlowPolynomial
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [hF2 i (by simpa using hi)]
    · intro ν hν
      unfold formalSlowPolynomial
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rcases Nat.lt_or_ge i j with hij | hij
      · simp [h true ν i (Or.inl hij)]
      · have hij' : i = j := by
          have := Finset.mem_range.mp hi
          omega
        rw [hij']
        simp [h true ν j (Or.inr ⟨rfl, hν⟩)]
    · intro ν hν
      unfold formalSlowPolynomial
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rcases Nat.lt_or_ge i j with hij | hij
      · simp [h false ν i (Or.inl hij)]
      · have hij' : i = j := by
          have := Finset.mem_range.mp hi
          omega
        rw [hij']
        simp [h false ν j (Or.inr ⟨rfl, hν⟩)]
  have heuler : (if j = 0 then (0 : ℂ) else formalEuler S (c₁ true μ (j - 1)) x -
      (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) * c₁ true μ (j - 1) x) =
      (if j = 0 then (0 : ℂ) else formalEuler S (c₂ true μ (j - 1)) x -
        (((j - 1 : ℕ) : ℂ) - (additiveFastPower S μ : ℂ)) * c₂ true μ (j - 1) x) := by
    by_cases hj : j = 0
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj]
      have hfun : c₁ true μ (j - 1) = c₂ true μ (j - 1) := h true μ (j - 1) (Or.inl (by omega))
      rw [hfun]
  unfold residualFormalNext
  cases kind with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      by_cases hcond : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
      · rw [if_pos hcond, if_pos hcond, hcomp]
      · rw [if_neg hcond, if_neg hcond]
  | true =>
      simp only [if_true]
      by_cases himb : additiveImbalance S μ = 0
      · rw [if_pos himb, if_pos himb]
      · rw [if_neg himb, if_neg himb, hcomp, hdrift, heuler]

/-! ## Agreement of the staged array with the final one -/

private theorem residualFormalInner_agrees {S : AdditiveBSpec} {j : ℕ}
    {μ : AdditiveFastIndex S} :
    ∀ N ≤ additiveFastDegree μ, ∀ (kind : Bool) (ν : AdditiveFastIndex S) (i : ℕ),
      (i < j ∨ (i = j ∧ additiveFastDegree ν < N)) →
        residualFormalInner S j (residualFormalOuter S j) N kind ν i =
          residualFormalCoeffs S kind ν i := by
  intro N
  induction N with
  | zero =>
      intro hN kind ν i hi
      funext x
      rcases hi with hi | ⟨hij, hi⟩
      · rw [show residualFormalInner S j (residualFormalOuter S j) 0 = residualFormalOuter S j
          from rfl]
        rw [residualFormalOuter_apply_of_lt (i := i) (j := j) hi]
        exact (residualFormalCoeffs_apply (S := S) (kind := kind) (μ := ν) (j := i) (x := x)).symm
      · omega
  | succ N ih =>
      intro hN kind ν i hi
      funext x
      rcases hi with hi | ⟨hij, hi⟩
      · rw [show residualFormalInner S j (residualFormalOuter S j) (N + 1) =
          residualFormalStep S j N
            (residualFormalInner S j (residualFormalOuter S j) N) from rfl]
        rw [residualFormalStep_apply_of_ne (j := j) (by omega)]
        exact congrFun (ih (by omega) kind ν i (Or.inl hi)) x
      · rw [hij]
        rw [show residualFormalInner S j (residualFormalOuter S j) (N + 1) =
          residualFormalStep S j N
            (residualFormalInner S j (residualFormalOuter S j) N) from rfl]
        by_cases hdeg : additiveFastDegree ν = N
        · rw [residualFormalStep_apply_self (j := j) hdeg,
            residualFormalCoeffs_apply (S := S) (kind := kind) (μ := ν) (j := j) (x := x), hdeg]
        · rw [residualFormalStep_apply_self_of_ne (j := j) hdeg]
          exact congrFun (ih (by omega) kind ν j (Or.inr ⟨rfl, by omega⟩)) x

/-- On the box, every formal coefficient is the value of the recursion read from the
formal coefficients themselves: the imbalanced ones satisfy
`Δ (1 + Z) c_j = F_j - (D_X c_{j-1} - (j - 1 - κ) c_{j-1})` and the drift is the balanced
composition. Source: `06-additive.tex:262–272,475–493`. -/
private lemma additiveImbalance_zero (S : AdditiveBSpec) :
    additiveImbalance S 0 = 0 := by
  simp [additiveImbalance, additiveLeftCharge, additiveRightCharge]

private lemma additiveLeftCharge_zero (S : AdditiveBSpec) :
    additiveLeftCharge S 0 = 0 := by
  simp [additiveLeftCharge]

theorem residualFormalCoeffs_eq_next (S : AdditiveBSpec) (kind : Bool) (μ : AdditiveFastIndex S)
    (j : ℕ) (x : AdditiveBSlowArguments S) (hx : x ∈ residualFormalFieldBox S) :
    residualFormalCoeffs S kind μ j x =
      residualFormalNext S (residualFormalCoeffs S) kind μ j x := by
  by_cases hdeg : additiveFastDegree μ = 0
  · have hμ : μ = 0 := by
      funext i
      have hterm := (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ i)
      simpa [additiveFastDegree] using hterm
    subst hμ
    cases kind with
    | false =>
        rw [(residualFormalCoeffs_support S).2 0 j x (Or.inl (additiveLeftCharge_zero S))]
        simp [residualFormalNext, additiveLeftCharge_zero, additiveImbalance_zero]
    | true =>
        rw [(residualFormalCoeffs_support S).1 0 j x (additiveImbalance_zero S)]
        simp [residualFormalNext, additiveImbalance_zero]
  · have hpos : 0 < additiveFastDegree μ := Nat.pos_of_ne_zero hdeg
    have hagree : ∀ (kind' : Bool) (ν : AdditiveFastIndex S) (i : ℕ),
        (i < j ∨ (i = j ∧ additiveFastDegree ν < additiveFastDegree μ)) →
          residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ) kind' ν i =
            residualFormalCoeffs S kind' ν i :=
      fun kind' ν i hi =>
        residualFormalInner_agrees (additiveFastDegree μ) (le_refl (additiveFastDegree μ)) kind' ν i hi
    have hzeroT_inner : ∀ i ≤ j,
        residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ) true 0 i = 0 := by
      intro i hi
      rcases Nat.lt_or_ge i j with hij | hij
      · rw [hagree true 0 i (Or.inl hij)]
        exact funext (fun y => (residualFormalCoeffs_support S).1 0 i y (additiveImbalance_zero S))
      · have hji : i = j := by omega
        rw [hji]
        funext y
        rw [residualFormalInner_apply_self (j := j) (N := additiveFastDegree μ)]
        rw [if_pos (by simpa [additiveFastDegree] using hpos)]
        simp [residualFormalNext, additiveImbalance_zero]
    have hzeroF_inner : ∀ i ≤ j,
        residualFormalInner S j (residualFormalOuter S j) (additiveFastDegree μ) false 0 i = 0 := by
      intro i hi
      rcases Nat.lt_or_ge i j with hij | hij
      · rw [hagree false 0 i (Or.inl hij)]
        exact funext (fun y =>
          (residualFormalCoeffs_support S).2 0 i y (Or.inl (additiveLeftCharge_zero S)))
      · have hji : i = j := by omega
        rw [hji]
        funext y
        rw [residualFormalInner_apply_self (j := j) (N := additiveFastDegree μ)]
        rw [if_pos (by simpa [additiveFastDegree] using hpos)]
        simp [residualFormalNext, additiveLeftCharge_zero, additiveImbalance_zero]
    have hzeroT_coeffs : ∀ i ≤ j, residualFormalCoeffs S true 0 i = 0 := fun i _ =>
      funext (fun y => (residualFormalCoeffs_support S).1 0 i y (additiveImbalance_zero S))
    have hzeroF_coeffs : ∀ i ≤ j, residualFormalCoeffs S false 0 i = 0 := fun i _ =>
      funext (fun y => (residualFormalCoeffs_support S).2 0 i y (Or.inl (additiveLeftCharge_zero S)))
    rw [residualFormalCoeffs_apply]
    exact residualFormalNext_congr hx hagree hzeroT_inner hzeroT_coeffs hzeroF_inner hzeroF_coeffs

end Hilbert16.AdditiveB
