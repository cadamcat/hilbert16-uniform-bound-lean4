import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Positivity of the formal layer exponentials of a primary clock
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exponentCoordinates_add_local (m : ℕ)
    (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
    have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by
      rw [h1]
      rfl
    have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by
      rw [h1]
      rfl
    simp only [exponentCoordinates, hfst, hsnd, ih]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Pi.add_apply]

private theorem exponentOfCoordinates_add_local (x y : Space m) :
    exponentOfCoordinates m (x + y) =
      exponentOfCoordinates m x + exponentOfCoordinates m y := by
  apply (exponentCoordinateEquiv m).symm.injective
  change exponentCoordinates m (exponentOfCoordinates m (x + y)) =
    exponentCoordinates m (exponentOfCoordinates m x + exponentOfCoordinates m y)
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_add_local,
    exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates]

private theorem exponentOfCoordinates_neg_local (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have h : exponentOfCoordinates m x + exponentOfCoordinates m (-x) = 0 := by
    simpa [exponentOfCoordinates_zero] using
      (exponentOfCoordinates_add_local x (-x)).symm
  calc
    exponentOfCoordinates m (-x) = 0 + exponentOfCoordinates m (-x) := by simp
    _ = (-exponentOfCoordinates m x + exponentOfCoordinates m x) +
        exponentOfCoordinates m (-x) := by simp
    _ = -exponentOfCoordinates m x +
        (exponentOfCoordinates m x + exponentOfCoordinates m (-x)) := by
      rw [add_assoc]
    _ = -exponentOfCoordinates m x + 0 := by rw [h]
    _ = -exponentOfCoordinates m x := by simp

private theorem exponentOfCoordinates_sub_local (x y : Space m) :
    exponentOfCoordinates m (x - y) =
      exponentOfCoordinates m x - exponentOfCoordinates m y := by
  calc
    exponentOfCoordinates m (x - y) =
        exponentOfCoordinates m (x + -y) := by rw [sub_eq_add_neg]
    _ = exponentOfCoordinates m x + exponentOfCoordinates m (-y) :=
      exponentOfCoordinates_add_local x (-y)
    _ = exponentOfCoordinates m x - exponentOfCoordinates m y := by
      rw [exponentOfCoordinates_neg_local, sub_eq_add_neg]

private theorem exponentOfCoordinates_pos_of_leading {m : ℕ} (c : Space m)
    (hleading : ∃ i, 0 < c i ∧ ∀ j, j < i → c j = 0) :
    0 < exponentOfCoordinates m c := by
  induction m with
  | zero =>
    rcases hleading with ⟨i, _, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    rcases hleading with ⟨i, hi, hzero⟩
    change toLex (0, (0 : Retest.FlagExponent m)) <
      toLex (c 0, exponentOfCoordinates m (Fin.tail c))
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hi0 : i = 0
    · exact Or.inl (by simpa [hi0] using hi)
    · have hval : 0 < i.val := by
        have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        omega
      have h0i : (0 : Fin (m + 1)) < i := hval
      have hc0 : c 0 = 0 := hzero 0 h0i
      let i' : Fin m := ⟨i.val - 1, by omega⟩
      have hisucc : i'.succ = i := by
        apply Fin.ext
        simp [i']
        omega
      have htail : ∃ j, 0 < (Fin.tail c) j ∧
          ∀ t, t < j → (Fin.tail c) t = 0 := by
        refine ⟨i', ?_, ?_⟩
        · simpa [Fin.tail, hisucc] using hi
        · intro t hti
          have hts : t.succ < i := by
            rw [← hisucc]
            exact Fin.succ_lt_succ_iff.mpr hti
          simpa [Fin.tail] using hzero t.succ hts
      refine Or.inr ⟨hc0.symm, ih (Fin.tail c) htail⟩

private theorem ordinaryGermAt_zero {n : ℕ} (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  simp only [ordinaryGermAt, dif_pos analyticAt_const]
  change ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const = 0
  apply Subtype.ext
  rfl

private theorem arrayPositive_add {m n : ℕ} {b : Space n}
    (a d : FlagArray m n b) (ha : ArrayPositive a) (hd : ArrayPositive d) :
    ArrayPositive (a + d) := by
  intro ν hν
  rw [Retest.CoefficientArray.coeff_add] at hν
  rcases Function.support_add _ _ hν with h | h
  · exact ha ν h
  · exact hd ν h

private theorem arrayPositive_finset_sum {ι : Type*} {m n : ℕ} {b : Space n}
    (s : Finset ι) (f : ι → FlagArray m n b)
    (h : ∀ i ∈ s, ArrayPositive (f i)) :
    ArrayPositive (∑ i ∈ s, f i) := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    simp [ArrayPositive]
  | @insert i s his ih =>
    intro h
    rw [Finset.sum_insert his]
    apply arrayPositive_add
    · exact h i (by simp)
    · apply ih
      intro j hj
      exact h j (by simp [hj])

private theorem arrayPositive_sum {ι : Type*} [Fintype ι] {m n : ℕ} {b : Space n}
    (f : ι → FlagArray m n b) (h : ∀ i, ArrayPositive (f i)) :
    ArrayPositive (∑ i, f i) := by
  classical
  exact arrayPositive_finset_sum Finset.univ f (by simpa using h)

private theorem flagMonomial_constant_support {m n : ℕ} {b : Space n}
    (c : Space m) (g : Space n → ℂ) :
    Function.support
        (((flagMonomial m c : FlagArray m n b) * flagConstant m g).coeff) ⊆
      ({exponentOfCoordinates m c} : Set (Retest.FlagExponent m)) := by
  intro ν hν
  obtain ⟨s, hs, t, ht, hst⟩ := Retest.CoefficientArray.support_mul_subset _ _ hν
  have hs' : s ∈ ({exponentOfCoordinates m c} : Set (Retest.FlagExponent m)) := by
    exact Retest.CoefficientArray.support_single_subset
      (g := exponentOfCoordinates m c) (r := (1 : ComplexOrdinaryGerm b)) hs
  have ht' : t ∈ ({0} : Set (Retest.FlagExponent m)) := by
    exact Retest.CoefficientArray.support_constantHom_subset _ ht
  simp only [Set.mem_singleton_iff] at hs' ht'
  simp only [Set.mem_singleton_iff]
  calc
    ν = s + t := hst.symm
    _ = exponentOfCoordinates m c + 0 := by rw [hs', ht']
    _ = exponentOfCoordinates m c := by simp

private theorem primaryScaleDecayTerm_positive {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (c : Space m) (o : Space n → ℝ)
    (i : Fin m) (hleading : ∃ i₀, 0 < c i₀ ∧ ∀ j, j < i₀ → c j = 0) :
    ArrayPositive
      (((flagConstant m (fun _ => ((c i : ℝ) : ℂ)) : FlagArray m n b) * formalScale D i) *
        (flagMonomial m c * flagConstant m (fun t => (Real.exp (-o t) : ℂ)))) := by
  by_cases hci : c i = 0
  · have hzero : (flagConstant m (fun _ => ((c i : ℝ) : ℂ)) : FlagArray m n b) = 0 := by
      have hfun : (fun _ : Space n => ((c i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
        funext t
        simp [hci]
      change Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
        (ordinaryGermAt b (fun _ => ((c i : ℝ) : ℂ))) = 0
      rw [hfun, ordinaryGermAt_zero]
      exact map_zero (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b))
    rw [hzero]
    simp [ArrayPositive]
  · rcases hleading with ⟨i₀, hi₀, hfirst⟩
    have hi₀le : i₀ ≤ i := by
      by_contra h
      have hlt : i < i₀ := lt_of_not_ge h
      exact hci (hfirst i hlt)
    have hrowfirst : 0 < (c - F.coefficient i) i₀ := by
      have htri := F.triangular i i₀ hi₀le
      simpa [htri] using hi₀
    have hrowzero : ∀ j, j < i₀ → (c - F.coefficient i) j = 0 := by
      intro j hj
      have htri := F.triangular i j ((le_of_lt hj).trans hi₀le)
      simp [hfirst j hj, htri]
    have hrowpos : 0 < exponentOfCoordinates m (c - F.coefficient i) :=
      exponentOfCoordinates_pos_of_leading (c - F.coefficient i)
        ⟨i₀, hrowfirst, hrowzero⟩
    have htermzero :
        Function.support
          ((flagConstant m (fun _ => ((c i : ℝ) : ℂ)) : FlagArray m n b).coeff) ⊆ {0} :=
      Retest.CoefficientArray.support_constantHom_subset _
    have hscaleConst :
        Function.support
          ((flagConstant m (fun t => (Real.exp (D.background t i) : ℂ)) : FlagArray m n b).coeff) ⊆ {0} :=
      Retest.CoefficientArray.support_constantHom_subset _
    have hmonomial :
        Function.support ((flagMonomial m (-(F.coefficient i)) : FlagArray m n b).coeff) ⊆
          ({-exponentOfCoordinates m (F.coefficient i)} : Set (Retest.FlagExponent m)) := by
      intro p hp
      have hp' : p ∈ {exponentOfCoordinates m (-(F.coefficient i))} :=
        Retest.CoefficientArray.support_single_subset
          (g := exponentOfCoordinates m (-(F.coefficient i)))
          (r := (1 : ComplexOrdinaryGerm b)) hp
      simpa [exponentOfCoordinates_neg_local] using hp'
    intro ν hν
    obtain ⟨s, hs, t, ht, hst⟩ := Retest.CoefficientArray.support_mul_subset _ _ hν
    obtain ⟨u, hu, v, hv, huv⟩ := Retest.CoefficientArray.support_mul_subset _ _ hs
    obtain ⟨p, hp, q, hq, hpq⟩ := Retest.CoefficientArray.support_mul_subset _ _ hv
    have hu0 : u = 0 := by
      exact Set.mem_singleton_iff.mp (htermzero hu)
    have hpval : p = -exponentOfCoordinates m (F.coefficient i) := by
      exact Set.mem_singleton_iff.mp (hmonomial hp)
    have hq0 : q = 0 := by
      exact Set.mem_singleton_iff.mp (hscaleConst hq)
    have htval : t = exponentOfCoordinates m c := by
      exact Set.mem_singleton_iff.mp
        (flagMonomial_constant_support c (fun t => (Real.exp (-o t) : ℂ)) ht)
    rw [← hst, ← huv, ← hpq, hu0, hpval, hq0, htval]
    simp only [zero_add, add_zero]
    have hexp : -exponentOfCoordinates m (F.coefficient i) +
        exponentOfCoordinates m c = exponentOfCoordinates m (c - F.coefficient i) := by
      calc
        -exponentOfCoordinates m (F.coefficient i) + exponentOfCoordinates m c =
            exponentOfCoordinates m c + -exponentOfCoordinates m (F.coefficient i) :=
          add_comm _ _
        _ = exponentOfCoordinates m c - exponentOfCoordinates m (F.coefficient i) :=
          (sub_eq_add_neg _ _).symm
        _ = exponentOfCoordinates m (c - F.coefficient i) :=
          (exponentOfCoordinates_sub_local _ _).symm
    rw [hexp]
    exact hrowpos

/- Proof sketch. Let `c = (A.primary r).coefficient`; by `positive_leading` its first nonzero entry `c i₀` is positive, so `0 < exponentOfCoordinates m c` (lexicographic order, induction on `m`). `formalDecay` is that monomial times a constant: its support is `{exponentOfCoordinates m c}` or empty (`CoefficientArray.coeff_single_mul`, `support_single_subset`). `formalClock * formalDecay = ∑_i C(c_i) monomial(c - F_i) C(e^{β_i - o}) + monomial(c) C(o e^{-o})` (`monomial_mul`); only `i` with `c_i ≠ 0` contribute, and then `i₀ ≤ i`, `F_i` vanishes at indices `≤ i` (`F.triangular`), so `c - F_i` has first nonzero entry `c i₀ > 0`. Supports of sums/products of constants with a monomial lie in the monomial exponent (`support_mul_subset`, `support_add`). -/
/-- For a primary clock the formal layer exponential `exp (-q)` and the clock-weighted exponential `q exp (-q)` have strictly positive support. Source: `07-regular.tex:436–457`. -/
theorem primary_formal_positive {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap model D) (j : Fin 2) {r : Fin A.primaryCount}
    (hr : A.clockExpression j = .primary r) :
    ArrayPositive (formalDecay D (A.clockExpression j)) ∧
      ArrayPositive (formalClock D (A.clockExpression j) * formalDecay D (A.clockExpression j)) := by
  rw [hr]
  let P := A.primary r
  let c : Space m := P.coefficient
  have hdecayPos : 0 < exponentOfCoordinates m c :=
    exponentOfCoordinates_pos_of_leading c P.positive_leading
  have hdecaySupport :
      Function.support (formalDecay D (ClockExpression.primary (primary := A.primary) r)).coeff ⊆
        {exponentOfCoordinates m c} := by
    simpa [formalDecay, c, P] using
      (flagMonomial_constant_support c
        (fun t => (Real.exp (-(P.ordinary.value t)) : ℂ)))
  constructor
  · intro ν hν
    have hmem : ν ∈ {exponentOfCoordinates m c} := hdecaySupport hν
    have heq : ν = exponentOfCoordinates m c := Set.mem_singleton_iff.mp hmem
    rw [heq]
    exact hdecayPos
  · change ArrayPositive
      (((∑ i : Fin m,
          (flagConstant m (fun _ => ((c i : ℝ) : ℂ)) * formalScale D i)) +
        flagConstant m (fun t => ((P.ordinary.value t : ℝ) : ℂ))) *
        (flagMonomial m c *
          flagConstant m (fun t => (Real.exp (-(P.ordinary.value t)) : ℂ))))
    rw [add_mul, Finset.sum_mul]
    apply arrayPositive_add
    · apply arrayPositive_sum
      intro i
      exact primaryScaleDecayTerm_positive D c P.ordinary.value i P.positive_leading
    · intro ν hν
      obtain ⟨s, hs, t, ht, hst⟩ := Retest.CoefficientArray.support_mul_subset _ _ hν
      have hs0 : s = 0 := by
        exact Set.mem_singleton_iff.mp
          (Retest.CoefficientArray.support_constantHom_subset _ hs)
      have htval : t = exponentOfCoordinates m c := by
        exact Set.mem_singleton_iff.mp
          (flagMonomial_constant_support c
            (fun t => (Real.exp (-(P.ordinary.value t)) : ℂ)) ht)
      rw [← hst, hs0, htval]
      simpa only [zero_add] using hdecayPos

end Hilbert16.OneRateLayers
