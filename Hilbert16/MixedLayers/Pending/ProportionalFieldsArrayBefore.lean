import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem exponentCoordinates_add_local (m : ℕ) (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
    have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by rw [h1]; rfl
    have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by rw [h1]; rfl
    simp only [exponentCoordinates, hfst, hsnd, ih]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Pi.add_apply]

private def prefixCoordinates (i : Fin m) (e : Retest.FlagExponent m) : Space i.val :=
  fun l => exponentCoordinates m e ⟨l.val, Nat.lt_of_lt_of_le l.isLt i.isLt.le⟩

private theorem prefixCoordinates_add (i : Fin m) (x y : Retest.FlagExponent m) :
    prefixCoordinates i (x + y) = prefixCoordinates i x + prefixCoordinates i y := by
  funext l
  simp [prefixCoordinates, exponentCoordinates_add_local]

private theorem exponentCoordinates_zero_local (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private def ArrayBefore (i : Fin m) (x : FlagArray m n b) : Prop :=
  ∀ e ∈ Function.support x.coeff, prefixCoordinates i e = 0

private theorem arrayBefore_zero (i : Fin m) : ArrayBefore i (0 : FlagArray m n b) := by
  intro e he
  simp only [Function.mem_support, Retest.CoefficientArray.coeff_zero, Pi.zero_apply] at he
  exact (he rfl).elim

private theorem arrayBefore_one (i : Fin m) : ArrayBefore i (1 : FlagArray m n b) := by
  intro e he
  have he0 : e = 0 := by
    by_contra hne
    have hz : (1 : FlagArray m n b).coeff e = 0 := by simp [hne]
    exact he (by simpa only [Function.mem_support] using hz)
  subst e
  funext l
  simp [prefixCoordinates, exponentCoordinates_zero_local]

private theorem arrayBefore_add (i : Fin m) {x y : FlagArray m n b}
    (hx : ArrayBefore i x) (hy : ArrayBefore i y) : ArrayBefore i (x + y) := by
  intro e he
  have he' : e ∈ Function.support (x.coeff + y.coeff) := by
    simpa only [Retest.CoefficientArray.coeff_add] using he
  rcases Function.support_add _ _ he' with h | h
  · exact hx e h
  · exact hy e h

private theorem arrayBefore_mul (i : Fin m) {x y : FlagArray m n b}
    (hx : ArrayBefore i x) (hy : ArrayBefore i y) : ArrayBefore i (x * y) := by
  intro e he
  rcases Retest.CoefficientArray.support_mul_subset x y he with ⟨u, hu, v, hv, huv⟩
  rw [← huv, prefixCoordinates_add, hx u hu, hy v hv]
  simp

private theorem arrayBefore_pow (i : Fin m) (x : FlagArray m n b) (p : ℕ)
    (hx : ArrayBefore i x) : ArrayBefore i (x ^ p) := by
  induction p with
  | zero => simpa using arrayBefore_one i
  | succ p ih =>
    rw [pow_succ]
    exact arrayBefore_mul i ih hx

private theorem arrayBefore_sum {ι : Type*} (i : Fin m) (s : Finset ι)
    (f : ι → FlagArray m n b) (hf : ∀ j ∈ s, ArrayBefore i (f j)) :
    ArrayBefore i (∑ j ∈ s, f j) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simpa using arrayBefore_zero i
  | @insert j s hjs ih =>
    intro hf
    rw [Finset.sum_insert hjs]
    apply arrayBefore_add
    · exact hf j (by simp)
    · apply ih
      intro j' hj'
      exact hf j' (by simp [hj'])

private theorem arrayBefore_fintype_sum {ι : Type*} [Fintype ι]
    (i : Fin m) (f : ι → FlagArray m n b) (hf : ∀ j, ArrayBefore i (f j)) :
    ArrayBefore i (∑ j, f j) := by
  classical
  simpa using arrayBefore_sum i (Finset.univ : Finset ι) f (by simpa using hf)

private theorem arrayBefore_constant (i : Fin m) (g : Space n → ℂ) :
    ArrayBefore i (flagConstant (n := n) (b := b) m g) := by
  intro e he
  have he' : e ∈ Function.support
      (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) (ordinaryGermAt b g)).coeff := by
    simpa [flagConstant] using he
  have he0 : e = 0 := by
    exact Set.mem_singleton_iff.mp
      (Retest.CoefficientArray.support_constantHom_subset (ordinaryGermAt b g) he')
  subst e
  funext l
  simp [prefixCoordinates, exponentCoordinates_zero_local]

private theorem arrayBefore_monomial (i : Fin m) (c : Space m)
    (hc : ∀ l : Fin m, l < i → c l = 0) :
    ArrayBefore i (flagMonomial (n := n) (b := b) m c) := by
  intro e he
  have hec : e = exponentOfCoordinates m c := by
    exact Set.mem_singleton_iff.mp
      (Retest.CoefficientArray.support_single_subset
        (g := exponentOfCoordinates m c) (r := (1 : ComplexOrdinaryGerm b)) he)
  subst e
  funext l
  simp only [prefixCoordinates, exponentCoordinates_ofCoordinates, Pi.zero_apply]
  exact hc ⟨l.val, Nat.lt_of_lt_of_le l.isLt i.isLt.le⟩
    (Fin.lt_iff_val_lt_val.mpr l.isLt)

private theorem arrayBefore_inverse_of_unit (i : Fin m) (x : FlagArray m n b)
    (hx : ArrayBefore i x) (hu : IsUnit x) :
    ArrayBefore i (Ring.inverse x) := by
  classical
  intro e he
  by_contra hne
  let pref : Space i.val := prefixCoordinates i e
  have hpref : pref ≠ 0 := by
    intro hzero
    exact hne (by simpa [pref] using hzero)
  let s : FlagArray m n b :=
    ⟨fun g => if prefixCoordinates i g = pref then (Ring.inverse x).coeff g else 0, by
      apply (Ring.inverse x).prefixLeftFinite.mono
      intro g hg
      by_contra hnot
      have hz : (Ring.inverse x).coeff g = 0 := by
        by_contra hne
        exact hnot (by change g ∈ Function.support (Ring.inverse x).coeff; exact hne)
      simp [hz] at hg⟩
  have hsSupport : Function.support s.coeff ⊆ Function.support (Ring.inverse x).coeff := by
    intro g hg
    by_contra hnot
    have hz : (Ring.inverse x).coeff g = 0 := by
      by_contra hne
      exact hnot (by change g ∈ Function.support (Ring.inverse x).coeff; exact hne)
    have : s.coeff g = 0 := by simp [s, hz]
    exact hg (by simpa only [Function.mem_support] using this)
  have hA : Retest.PrefixLeftFinite (Function.support x.coeff) := x.prefixLeftFinite
  have hB : Retest.PrefixLeftFinite (Function.support (Ring.inverse x).coeff) :=
    (Ring.inverse x).prefixLeftFinite
  have hcoeff (g : Retest.FlagExponent m) :
      (x * s).coeff g = if prefixCoordinates i g = pref then
        (x * Ring.inverse x).coeff g else 0 := by
    rw [Retest.CoefficientArray.coeff_mul_of_support_subset x s hA hB
      Set.Subset.rfl hsSupport g,
      Retest.CoefficientArray.coeff_mul_of_support_subset x (Ring.inverse x) hA hB
      Set.Subset.rfl Set.Subset.rfl g]
    by_cases hg : prefixCoordinates i g = pref
    · rw [if_pos hg]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      have hprefix : prefixCoordinates i p.2 = prefixCoordinates i g := by
        rw [← hp'.2.2, prefixCoordinates_add, hx p.1 hp'.1]
        simp
      simp [s, hprefix, hg]
    · rw [if_neg hg]
      apply Finset.sum_eq_zero
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      have hprefix : prefixCoordinates i p.2 = prefixCoordinates i g := by
        rw [← hp'.2.2, prefixCoordinates_add, hx p.1 hp'.1]
        simp
      have hneq : prefixCoordinates i p.2 ≠ pref := by simpa [hprefix] using hg
      simp [s, hneq]
  have hprod : x * s = 0 := by
    apply Retest.CoefficientArray.ext
    funext g
    rw [hcoeff]
    by_cases hg : prefixCoordinates i g = pref
    · have hg0 : g ≠ 0 := by
        intro hz
        subst g
        have hp0 : prefixCoordinates i (0 : Retest.FlagExponent m) = 0 := by
          funext l
          simp [prefixCoordinates, exponentCoordinates_zero_local]
        exact hpref (by rw [hp0] at hg; exact hg.symm)
      have hinv : x * Ring.inverse x = 1 := by
        calc
          x * Ring.inverse x = Ring.inverse x * x := mul_comm _ _
          _ = 1 := Ring.inverse_mul_cancel x hu
      have hzero : (x * Ring.inverse x).coeff g = 0 := by
        rw [hinv]
        simp [hg0]
      rw [if_pos hg, hzero]
      simp [hg0]
    · simp [hg]
  have hsZero : s = 0 := by
    have hinv : Ring.inverse x * x = 1 := Ring.inverse_mul_cancel x hu
    calc
      s = 1 * s := by simp
      _ = (Ring.inverse x * x) * s := by rw [hinv]
      _ = Ring.inverse x * (x * s) := by ac_rfl
      _ = 0 := by rw [hprod]; simp
  have hse : s.coeff e = (Ring.inverse x).coeff e := by
    simp [s, pref]
  have he' : s.coeff e ≠ 0 := by simpa [hse] using he
  have hz : s.coeff e = 0 := by rw [hsZero]; rfl
  exact he' hz

private theorem arrayBefore_inverse (i : Fin m) (x : FlagArray m n b)
    (hx : ArrayBefore i x) : ArrayBefore i (Ring.inverse x) := by
  by_cases hu : IsUnit x
  · exact arrayBefore_inverse_of_unit i x hx hu
  · rw [Ring.inverse_non_unit x hu]
    exact arrayBefore_zero i

private theorem ordinaryGermAt_zero_local (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  simp only [ordinaryGermAt, dif_pos analyticAt_const]
  change ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const = 0
  apply Subtype.ext
  rfl

private theorem flagConstant_zero_local :
    flagConstant m (fun _ : Space n => (0 : ℂ)) = (0 : FlagArray m n b) := by
  unfold flagConstant
  rw [ordinaryGermAt_zero_local]
  exact map_zero _

private theorem arrayBefore_formalScale (i j : Fin m) (hij : i ≤ j) :
    ArrayBefore i (formalScale D j) := by
  unfold formalScale
  apply arrayBefore_mul
  · apply arrayBefore_monomial
    intro l hl
    have hlj : l ≤ j := by omega
    simp [F.triangular j l hlj]
  · exact arrayBefore_constant i _

private theorem arrayBefore_formalClock (i : Fin m) (q : ClockExpression D A.primaryCount A.primary)
    (hq : ∀ l : Fin m, l < i → clockCoefficient q l = 0) :
    ArrayBefore i (formalClock D q) := by
  cases q with
  | ordinary v => exact arrayBefore_constant i _
  | primary r =>
    change ArrayBefore i
      ((∑ j : Fin m,
        flagConstant m (fun _ => ((A.primary r).coefficient j : ℂ)) * formalScale D j) +
        flagConstant m (fun t => ((A.primary r).ordinary.value t : ℂ)))
    apply arrayBefore_add
    · apply arrayBefore_fintype_sum
      intro j
      by_cases hj : j < i
      · have hc : (A.primary r).coefficient j = 0 := by
          simpa [clockCoefficient] using hq j hj
        have hconst : flagConstant (n := n) (b := b) m
            (fun _ : Space n => (((A.primary r).coefficient j : ℝ) : ℂ)) =
              (0 : FlagArray m n b) := by
          have hfun : (fun _ : Space n => (((A.primary r).coefficient j : ℝ) : ℂ)) =
              fun _ => (0 : ℂ) := by funext t; simp [hc]
          rw [hfun, flagConstant_zero_local]
        simpa [hconst] using arrayBefore_zero i
      · have hij : i ≤ j := by omega
        exact arrayBefore_mul i (arrayBefore_constant i _) (arrayBefore_formalScale i j hij)
    · exact arrayBefore_constant i _

private theorem arrayBefore_formalDecayRate (i : Fin m) (q : ClockExpression D A.primaryCount A.primary)
    (hq : ∀ l : Fin m, l < i → clockCoefficient q l = 0) (ρ : ℝ) :
    ArrayBefore i (formalDecayRate D q ρ) := by
  cases q with
  | ordinary v => exact arrayBefore_constant i _
  | primary r =>
    change ArrayBefore i
      (flagMonomial m (ρ • (A.primary r).coefficient) *
        flagConstant m (fun t => (Real.exp (-(ρ * (A.primary r).ordinary.value t)) : ℂ)))
    apply arrayBefore_mul
    · apply arrayBefore_monomial
      intro l hl
      have hc : (A.primary r).coefficient l = 0 := by
        simpa [clockCoefficient] using hq l hl
      simp [hc]
    · exact arrayBefore_constant i _

private theorem arrayBefore_mixedMonomial (i : Fin m)
    (hq : ∀ l : Fin m, l < i →
      clockCoefficient (A.clockExpression 0) l = 0 ∧
      clockCoefficient (A.clockExpression 1) l = 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0) :
    ArrayBefore i (mixedMonomialArray A μ) := by
  have hq₀ : ∀ l : Fin m, l < i → clockCoefficient (A.clockExpression 0) l = 0 :=
    fun l hl => (hq l hl).1
  have hq₁ : ∀ l : Fin m, l < i → clockCoefficient (A.clockExpression 1) l = 0 :=
    fun l hl => (hq l hl).2
  have hclock₀ : ArrayBefore i (formalClock D (A.clockExpression 0)) :=
    arrayBefore_formalClock i (A.clockExpression 0) hq₀
  have hclock₁ : ArrayBefore i (formalClock D (A.clockExpression 1)) :=
    arrayBefore_formalClock i (A.clockExpression 1) hq₁
  have hinv₀ : ArrayBefore i (Ring.inverse (formalClock D (A.clockExpression 0))) :=
    arrayBefore_inverse i _ hclock₀
  have hinv₁ : ArrayBefore i (Ring.inverse (formalClock D (A.clockExpression 1))) :=
    arrayBefore_inverse i _ hclock₁
  have hdecay₀ : ArrayBefore i (formalDecayRate D (A.clockExpression 0) (μ.rate 0)) :=
    arrayBefore_formalDecayRate i (A.clockExpression 0) hq₀ (μ.rate 0)
  have hdecay₁ : ArrayBefore i (formalDecayRate D (A.clockExpression 1) (μ.rate 1)) :=
    arrayBefore_formalDecayRate i (A.clockExpression 1) hq₁ (μ.rate 1)
  have hdet : formalDetuning A μ.slope = formalClock D (A.clockExpression 1) := by
    rw [hslope]
    simpa using (show formalDetuning A 0 = formalClock D (A.clockExpression 1) from by
      simp [formalDetuning, flagConstant_zero_local])
  have hdetBefore : ArrayBefore i (formalDetuning A μ.slope) := by rw [hdet]; exact hclock₁
  have hdetInvBefore : ArrayBefore i (Ring.inverse (formalDetuning A μ.slope)) := by
    rw [hdet]
    exact hinv₁
  unfold mixedMonomialArray
  apply arrayBefore_mul
  · apply arrayBefore_mul
    · apply arrayBefore_mul
      · exact arrayBefore_mul i hdecay₀ hdecay₁
      · exact arrayBefore_mul i (arrayBefore_pow i _ _ hclock₀)
          (arrayBefore_pow i _ _ hclock₁)
    · exact arrayBefore_mul i (arrayBefore_pow i _ _ hinv₀)
        (arrayBefore_pow i _ _ hinv₁)
  · exact arrayBefore_mul i (arrayBefore_pow i _ _ hdetBefore)
      (arrayBefore_pow i _ _ hdetInvBefore)

private theorem mixedMonomialShift_slope (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

private theorem mixedComparableJet_monomial_shape {S : MixedSpec} [Countable (OrderedMixedTree S)]
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (word : List (Fin a)) (c₀ : ℝ)
    (p : ℕ) :
    let μ := (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p
    μ.slope = 0 := by
  classical
  induction word generalizing p with
  | nil =>
    change ((mixedComparableComplexRecipe S c₀).monomial p).slope = 0
    unfold mixedComparableComplexRecipe
    dsimp
    split_ifs with h
    · cases h.choose <;> simp [mixedComparableMonomial]
    · simp [mixedComparableMonomial]
  | cons j rest ih =>
    have h := ih (p / 11)
    change (mixedMonomialShift
      ((MixedComplexRecipe.jet C rest (mixedComparableComplexRecipe S c₀)).monomial (p / 11))
      (p % 11)).slope = 0
    rw [mixedMonomialShift_slope]
    exact h

private theorem arrayBefore_flagSum (i : Fin m) (f : ℕ → FlagArray m n b)
    (hf : ∀ p, ArrayBefore i (f p)) :
    ArrayBefore i (flagSum f) := by
  classical
  unfold ArrayBefore flagSum arrayOfCoeff
  by_cases hs : Retest.PrefixLeftFinite (Function.support fun e => ∑ᶠ p, (f p).coeff e)
  · simp only [dif_pos hs, Function.mem_support]
    intro e he
    have hex : ∃ p, (f p).coeff e ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact he (finsum_eq_zero_of_forall_eq_zero hall)
    obtain ⟨p, hp⟩ := hex
    exact hf p e (by simpa only [Function.mem_support] using hp)
  · simp [hs]

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/- Proof sketch. Each term of `mixedTerminalArray` is a flag constant times `mixedMonomialArray A μ`; its support consists of
exponents `rate₀ c_L + rate₁ c_W + …`-type combinations of the clock coefficient vectors (vanishing below the leading node,
`clock_lead`) and of the `formalScale`/`formalClock` inverse expansions (rows `F_l` with `l ≥ i`, vanishing up to `l`); so every
exponent with nonzero coefficient vanishes below `i` (`flagSum`, `arrayOfCoeff`). -/
include X in
theorem array_before : ∀ sign (e : Space m),
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A) sign).coeff (exponentOfCoordinates m e) ≠ 0 →
    ∀ l : Fin m, l < mixedLeadNode A → e l = 0 := by
  classical
  let i : Fin m := mixedLeadNode A
  let r₀ := (mixed_first_clock_primary A).choose
  have hclock₀ : A.clockExpression 0 = .primary r₀ :=
    (mixed_first_clock_primary A).choose_spec
  have hcoeff₀ : clockCoefficients (A.clockExpression 0) = (mixedPrimary A).coefficient := by
    rw [hclock₀]
    rfl
  have hfirstBefore : ∀ l : Fin m, l < i → clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hl
    rw [hcoeff₀]
    exact (mixedPrimary A).positive_leading.choose_spec.2 l hl
  have hsecondBefore : ∀ l : Fin m, l < i → clockCoefficients (A.clockExpression 1) l = 0 := by
    intro l hl
    have h : clockCoefficients (A.clockExpression 1) l =
        c₀ * clockCoefficients (A.clockExpression 0) l := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun X.proportional l
    rw [hfirstBefore l hl] at h
    simpa using h
  have hcoeffLead (j : Fin 2) :
      ∀ l : Fin m, l < i → clockCoefficient (A.clockExpression j) l = 0 := by
    intro l hl
    have hclockZero : clockCoefficients (A.clockExpression j) l = 0 := by
      cases j using Fin.cases with
      | zero => exact hfirstBefore l hl
      | succ j =>
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact hsecondBefore l hl
    have hsame : clockCoefficients (A.clockExpression j) =
        clockCoefficient (A.clockExpression j) := by
      cases A.clockExpression j <;> rfl
    rw [← hsame]
    exact hclockZero
  have hboth (l : Fin m) (hl : l < i) :
      clockCoefficient (A.clockExpression 0) l = 0 ∧
        clockCoefficient (A.clockExpression 1) l = 0 :=
    ⟨hcoeffLead 0 l hl, hcoeffLead 1 l hl⟩
  let R : MixedTerminalRecipe a :=
    (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C
  have hterm (sign : Bool) (p : ℕ) :
      ArrayBefore i (mixedTerm R A sign p) := by
    have hshape := mixedComparableJet_monomial_shape C word c₀ p
    have hslope : (R.monomial sign p).slope = 0 := by
      simpa [R, MixedComplexRecipe.restrict] using hshape
    unfold mixedTerm
    apply arrayBefore_mul
    · exact arrayBefore_constant i _
    · exact arrayBefore_mixedMonomial i (fun l hl => hboth l hl)
        (R.monomial sign p) hslope
  intro sign e hne l hl
  have harray : ArrayBefore i
      (flagSum (mixedTerm R A sign)) := by
    apply arrayBefore_flagSum
    intro p
    exact hterm sign p
  have hcoeff : (flagSum (mixedTerm R A sign)).coeff (exponentOfCoordinates m e) ≠ 0 := by
    simpa [R, mixedTerminalArray] using hne
  have hprefix : prefixCoordinates i (exponentOfCoordinates m e) = 0 :=
    harray (exponentOfCoordinates m e) hcoeff
  have hcoord := congrFun hprefix
    ⟨l.val, Fin.lt_iff_val_lt_val.mp hl⟩
  simpa [prefixCoordinates, exponentCoordinates_ofCoordinates] using hcoord

end MixedComparableChart

end Hilbert16.MixedLayers
