import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastExponentCoordinates_add (x y : Hilbert16.Retest.FlagExponent m) :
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

private theorem fastExponentCoordinates_zero :
    exponentCoordinates m (0 : Hilbert16.Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private def fastEarlyZero (lead : Fin m) (e : Hilbert16.Retest.FlagExponent m) : Prop :=
  ∀ l : Fin m, l < lead → exponentCoordinates m e l = 0

private theorem fastEarlyZero_zero (lead : Fin m) :
    fastEarlyZero lead (0 : Hilbert16.Retest.FlagExponent m) := by
  intro l hl
  rw [fastExponentCoordinates_zero]
  rfl

private theorem fastEarlyZero_add {lead : Fin m} {e f : Hilbert16.Retest.FlagExponent m}
    (he : fastEarlyZero lead e) (hf : fastEarlyZero lead f) : fastEarlyZero lead (e + f) := by
  intro l hl
  have h := congrFun (fastExponentCoordinates_add e f) l
  simpa only [Pi.add_apply, he l hl, hf l hl, zero_add] using h

private theorem fastExponentCoordinates_neg (e : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (-e) = -exponentCoordinates m e := by
  have hsum : exponentCoordinates m e + exponentCoordinates m (-e) = 0 := by
    rw [← fastExponentCoordinates_add]
    simp [fastExponentCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hsum)

private theorem fastEarlyZero_neg {lead : Fin m} {e : Hilbert16.Retest.FlagExponent m}
    (he : fastEarlyZero lead e) : fastEarlyZero lead (-e) := by
  intro l hl
  simpa [he l hl] using congrFun (fastExponentCoordinates_neg e) l

private noncomputable def fastEarlyProjection {R : Type*} [Zero R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) : Hilbert16.Retest.CoefficientArray m R := by
  classical
  exact ⟨fun e => if fastEarlyZero lead e then a.coeff e else 0, a.prefixLeftFinite.mono (by
    intro e he
    change (if fastEarlyZero lead e then a.coeff e else 0) ≠ 0 at he
    by_contra hnot
    have hzero : a.coeff e = 0 := by
      by_contra hne
      exact hnot (by change a.coeff e ≠ 0; exact hne)
    by_cases hEarly : fastEarlyZero lead e
    · exact he (by simp [hEarly, hzero])
    · exact he (by simp [hEarly]))⟩

private theorem fastEarlyProjection_support_subset {R : Type*} [Zero R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) :
    Function.support (fastEarlyProjection lead a).coeff ⊆ Function.support a.coeff := by
  classical
  intro e he
  change (if fastEarlyZero lead e then a.coeff e else 0) ≠ 0 at he
  by_cases h : fastEarlyZero lead e
  · simpa [h] using he
  · simp [h] at he

private theorem fastEarlyProjection_support_early {R : Type*} [Zero R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) :
    Function.support (fastEarlyProjection lead a).coeff ⊆ {e | fastEarlyZero lead e} := by
  classical
  intro e he
  change (if fastEarlyZero lead e then a.coeff e else 0) ≠ 0 at he
  by_cases hEarly : fastEarlyZero lead e
  · exact hEarly
  · simp [hEarly] at he

private theorem fastCoeffMulSupportSubset {R : Type*} [Ring R]
    (a b : Hilbert16.Retest.CoefficientArray m R) {A B : Set (Hilbert16.Retest.FlagExponent m)}
    (hA : Hilbert16.Retest.PrefixLeftFinite A) (hB : Hilbert16.Retest.PrefixLeftFinite B)
    (ha : Function.support a.coeff ⊆ A) (hb : Function.support b.coeff ⊆ B)
    (e : Hilbert16.Retest.FlagExponent m) :
    (a * b).coeff e =
      ∑ p ∈ Finset.antidiagonal hA.isPWO hB.isPWO e, a.coeff p.1 * b.coeff p.2 := by
  classical
  rw [Hilbert16.Retest.CoefficientArray.coeff_mul]
  apply Finset.sum_subset
  · intro p hp
    rcases Finset.mem_antidiagonal.mp hp with ⟨hpa, hpb, hsum⟩
    exact Finset.mem_antidiagonal.mpr ⟨ha hpa, hb hpb, hsum⟩
  · intro p hp hnot
    by_cases hzero : a.coeff p.1 = 0
    · simp [hzero]
    · have hzero' : b.coeff p.2 = 0 := by
        by_contra hne
        apply hnot
        rcases Finset.mem_antidiagonal.mp hp with ⟨_, _, hsum⟩
        have hpa : p.1 ∈ Function.support a.coeff := by
          change a.coeff p.1 ≠ 0
          exact hzero
        have hpb : p.2 ∈ Function.support b.coeff := by
          change b.coeff p.2 ≠ 0
          exact hne
        exact Finset.mem_antidiagonal.mpr ⟨hpa, hpb, hsum⟩
      simp [hzero']

private theorem fastEarlyProjection_mul {R : Type*} [CommRing R] (lead : Fin m)
    (a b : Hilbert16.Retest.CoefficientArray m R)
    (ha : Function.support a.coeff ⊆ {e | fastEarlyZero lead e}) :
    fastEarlyProjection lead (a * b) = a * fastEarlyProjection lead b := by
  classical
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  by_cases he : fastEarlyZero lead e
  · have hA : Hilbert16.Retest.PrefixLeftFinite (Function.support a.coeff) := a.prefixLeftFinite
    have hB : Hilbert16.Retest.PrefixLeftFinite (Function.support b.coeff) := b.prefixLeftFinite
    have hprojB := fastEarlyProjection_support_subset lead b
    have hprojected : (fastEarlyProjection lead (a * b)).coeff e = (a * b).coeff e := by
      simp [fastEarlyProjection, he]
    rw [hprojected,
      fastCoeffMulSupportSubset a b hA hB Set.Subset.rfl Set.Subset.rfl e,
      fastCoeffMulSupportSubset a (fastEarlyProjection lead b) hA hB Set.Subset.rfl hprojB e]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hzero : a.coeff p.1 = 0
    · simp [hzero]
    · have hpa : p.1 ∈ Function.support a.coeff := by
        change a.coeff p.1 ≠ 0
        exact hzero
      have hpaEarly := ha hpa
      rcases Finset.mem_antidiagonal.mp hp with ⟨_, _, hsum⟩
      have hpbEarly : fastEarlyZero lead p.2 := by
        intro l hl
        have hcoord := congrFun (fastExponentCoordinates_add p.1 p.2) l
        rw [hsum] at hcoord
        rw [Pi.add_apply, hpaEarly l hl] at hcoord
        rw [he l hl] at hcoord
        simpa using hcoord.symm
      simp [fastEarlyProjection, hpbEarly]
  · have hprod : Function.support (a * fastEarlyProjection lead b).coeff ⊆
        {e | fastEarlyZero lead e} := by
      intro x hx
      rcases Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ hx with
        ⟨u, hu, v, hv, rfl⟩
      exact fastEarlyZero_add (ha hu) (fastEarlyProjection_support_early lead b hv)
    have hz : (a * fastEarlyProjection lead b).coeff e = 0 := by
      by_contra hne
      exact he (hprod (by change (a * fastEarlyProjection lead b).coeff e ≠ 0; exact hne))
    have hprojected : (fastEarlyProjection lead (a * b)).coeff e = 0 := by
      simp [fastEarlyProjection, he]
    rw [hprojected, hz]

private theorem fastEarlyProjection_one {R : Type*} [Ring R] (lead : Fin m) :
    fastEarlyProjection lead (1 : Hilbert16.Retest.CoefficientArray m R) = 1 := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  by_cases he : e = 0
  · subst e
    simp [fastEarlyProjection, fastEarlyZero_zero]
  · simp [fastEarlyProjection, he]

private theorem fastInverse_support_early_of_unit {R : Type*} [CommRing R]
    (lead : Fin m) (a : Hilbert16.Retest.CoefficientArray m R) (haUnit : IsUnit a)
    (ha : Function.support a.coeff ⊆ {e | fastEarlyZero lead e}) :
    Function.support (Ring.inverse a).coeff ⊆ {e | fastEarlyZero lead e} := by
  classical
  have hmulProjection := fastEarlyProjection_mul lead a (Ring.inverse a) ha
  have hmul : a * Ring.inverse a = 1 := Ring.mul_inverse_cancel a haUnit
  have hprojectedMul : a * fastEarlyProjection lead (Ring.inverse a) = 1 := by
    calc
      a * fastEarlyProjection lead (Ring.inverse a) =
          fastEarlyProjection lead (a * Ring.inverse a) := hmulProjection.symm
      _ = 1 := by rw [hmul, fastEarlyProjection_one]
  have hsame : fastEarlyProjection lead (Ring.inverse a) = Ring.inverse a := by
    have h := congrArg (fun x => Ring.inverse a * x) (hprojectedMul.trans hmul.symm)
    calc
      fastEarlyProjection lead (Ring.inverse a) =
          Ring.inverse a * (a * fastEarlyProjection lead (Ring.inverse a)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel a haUnit, one_mul]
      _ = Ring.inverse a * (a * Ring.inverse a) := h
      _ = Ring.inverse a := by
        rw [← mul_assoc, Ring.inverse_mul_cancel a haUnit, one_mul]
  rw [← hsame]
  exact fastEarlyProjection_support_early lead (Ring.inverse a)

private theorem fastInverse_support_early {R : Type*} [CommRing R]
    (lead : Fin m) (a : Hilbert16.Retest.CoefficientArray m R)
    (ha : Function.support a.coeff ⊆ {e | fastEarlyZero lead e}) :
    Function.support (Ring.inverse a).coeff ⊆ {e | fastEarlyZero lead e} := by
  by_cases haUnit : IsUnit a
  · exact fastInverse_support_early_of_unit lead a haUnit ha
  · rw [Ring.inverse_non_unit a haUnit]
    intro e he
    simp at he

private theorem fastArrayCoeff_sum {ι : Type*} [Fintype ι] {R : Type*} [Ring R]
    (f : ι → Hilbert16.Retest.CoefficientArray m R)
    (e : Hilbert16.Retest.FlagExponent m) :
    (∑ i, f i).coeff e = ∑ i, (f i).coeff e := by
  classical
  have hsum (s : Finset ι) :
      (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi, Hilbert16.Retest.CoefficientArray.coeff_add,
          Pi.add_apply, ih]
  simpa using hsum (Finset.univ : Finset ι)

private theorem fastFiniteSumSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [Ring R] (f : ι → Hilbert16.Retest.CoefficientArray m R) :
    Function.support (fun e => (∑ i, f i).coeff e) ⊆ ⋃ i, Function.support (f i).coeff := by
  intro e he
  have hcoeff : (∑ i, f i).coeff e ≠ 0 := by
    simpa only [Function.mem_support] using he
  have hsum : (∑ i, (f i).coeff e) ≠ 0 := by
    simpa only [fastArrayCoeff_sum] using hcoeff
  by_contra hnot
  have hz : ∀ i, (f i).coeff e = 0 := by
    intro i
    have hmem : e ∉ Function.support (f i).coeff := by
      intro hm
      exact hnot (Set.mem_iUnion.mpr ⟨i, hm⟩)
    simpa [Function.mem_support] using hmem
  exact hsum (Fintype.sum_eq_zero (fun i => (f i).coeff e) hz)

private theorem fastFlagSumSupport {R : Type*} [Ring R] (f : ℕ → Hilbert16.Retest.CoefficientArray m R) :
    Function.support (Hilbert16.OneRateLayers.flagSum f).coeff ⊆
      ⋃ p, Function.support (f p).coeff := by
  classical
  intro e he
  unfold Hilbert16.OneRateLayers.flagSum Hilbert16.OneRateLayers.arrayOfCoeff at he
  by_cases hpf : Hilbert16.Retest.PrefixLeftFinite
      (Function.support (fun e => ∑ᶠ p, (f p).coeff e))
  · simp only [dif_pos hpf] at he
    by_contra hnot
    have hz : ∀ p, (f p).coeff e = 0 := by
      intro p
      by_contra hp
      exact hnot (Set.mem_iUnion.mpr ⟨p, by change (f p).coeff e ≠ 0; exact hp⟩)
    have hsum : (∑ᶠ p, (f p).coeff e) = 0 := by
      rw [finsum_congr hz, finsum_zero]
    exact he hsum
  · exact False.elim (he (by simp [hpf]))

private theorem fastOrdinaryGermAt_zero (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  dsimp [ordinaryGermAt]
  split_ifs with h
  · apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  · rfl

private theorem fastFlagMonomial_support_before (lead : Fin m) (x : Space m)
    (hx : ∀ l : Fin m, l < lead → x l = 0) :
    Function.support ((Hilbert16.OneRateLayers.flagMonomial (m := m) (n := n) (b := b) x).coeff) ⊆
      {e | fastEarlyZero lead e} := by
  intro e he
  have he' : e = exponentOfCoordinates m x :=
    Set.mem_singleton_iff.mp
      (Hilbert16.Retest.CoefficientArray.support_single_subset
        (g := exponentOfCoordinates m x) (r := (1 : ComplexOrdinaryGerm b)) he)
  intro l hl
  rw [he', exponentCoordinates_ofCoordinates]
  exact hx l hl

private theorem fastFlagConstant_support_before (lead : Fin m) (f : Space n → ℂ) :
    Function.support ((flagConstant (m := m) (n := n) (b := b) f).coeff) ⊆
      {e | fastEarlyZero lead e} := by
  have hconstant : Function.support
      (flagConstant (m := m) (n := n) (b := b) f).coeff ⊆ {0} := by
    simpa only [flagConstant] using
      (Hilbert16.Retest.CoefficientArray.support_constantHom_subset
        (ordinaryGermAt b f))
  intro e he
  have he0 : e = 0 := Set.mem_singleton_iff.mp (hconstant he)
  rw [he0]
  exact fastEarlyZero_zero lead

private theorem fastSupportEarly_mul (lead : Fin m) (x y : FlagArray m n b)
    (hx : Function.support x.coeff ⊆ {e | fastEarlyZero lead e})
    (hy : Function.support y.coeff ⊆ {e | fastEarlyZero lead e}) :
    Function.support (x * y).coeff ⊆ {e | fastEarlyZero lead e} := by
  intro e he
  rcases Hilbert16.Retest.CoefficientArray.support_mul_subset x y he with
    ⟨u, hu, v, hv, rfl⟩
  exact fastEarlyZero_add (hx hu) (hy hv)

private theorem fastClockRow_support_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) :
    ∀ l : Fin m, l < g.leadingNode 1 → g.clockRow c l = 0 := by
  have hdom : g.leadingNode 1 < g.leadingNode 0 := by
    simpa [otherMixedClock] using g.dominant_earlier
  intro l hl
  fin_cases c
  · simpa [MixedUnbalancedGeometry.clockRow] using
      g.leading_before 0 l (hl.trans hdom)
  · simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before 1 l hl

private theorem fastFormalScale_support_before (lead j : Fin m) (hle : lead ≤ j) :
    Function.support ((formalScale D j).coeff) ⊆ {e | fastEarlyZero lead e} := by
  apply fastSupportEarly_mul lead (flagMonomial m (-(F.coefficient j)))
    (flagConstant m (fun t => (Real.exp (D.background t j) : ℂ)))
  · exact fastFlagMonomial_support_before lead (-(F.coefficient j)) (by
      intro l hl
      have htri := F.triangular j l ((le_of_lt hl).trans hle)
      simp [htri])
  · exact fastFlagConstant_support_before lead
      (fun t => (Real.exp (D.background t j) : ℂ))

private theorem fastFormalDecayRate_support_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) (ρ : ℝ) :
    Function.support ((formalDecayRate D (A.clockExpression c) ρ).coeff) ⊆
      {e | fastEarlyZero (g.leadingNode 1) e} := by
  rw [g.primary_eq c]
  apply fastSupportEarly_mul (g.leadingNode 1)
    (flagMonomial m (ρ • g.clockRow c))
    (flagConstant m (fun t => (Real.exp (-(ρ * (A.primary (g.primaryIndex c)).ordinary.value t)) : ℂ)))
  · exact fastFlagMonomial_support_before (g.leadingNode 1) (ρ • g.clockRow c) (by
      intro l hl
      have hrow := fastClockRow_support_before g c l hl
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hrow]
      simp)
  · exact fastFlagConstant_support_before (g.leadingNode 1)
      (fun t => (Real.exp (-(ρ * (A.primary (g.primaryIndex c)).ordinary.value t)) : ℂ))

private theorem fastFormalClock_support_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) :
    Function.support ((formalClock D (A.clockExpression c)).coeff) ⊆
      {e | fastEarlyZero (g.leadingNode 1) e} := by
  rw [g.primary_eq c]
  let r := g.primaryIndex c
  let P := A.primary r
  let T : Fin m → FlagArray m n b := fun j =>
    flagConstant m (fun _ => ((P.coefficient j : ℝ) : ℂ)) * formalScale D j
  let O : FlagArray m n b := flagConstant m (fun t => ((P.ordinary.value t : ℝ) : ℂ))
  intro e he
  change (formalClock D (.primary r)).coeff e ≠ 0 at he
  change (((∑ j, T j) + O).coeff e) ≠ 0 at he
  by_cases he0 : e = 0
  · rw [he0]
    exact fastEarlyZero_zero (g.leadingNode 1)
  · have hO : Function.support O.coeff ⊆ {0} := by
      change Function.support
        ((Hilbert16.Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
          (ordinaryGermAt b (fun t => ((P.ordinary.value t : ℝ) : ℂ)))).coeff) ⊆ {0}
      exact Hilbert16.Retest.CoefficientArray.support_constantHom_subset _
    have hOe : O.coeff e = 0 := by
      by_contra hne
      have hmem : e ∈ Function.support O.coeff := by
        change O.coeff e ≠ 0
        exact hne
      exact he0 (Set.mem_singleton_iff.mp (hO hmem))
    have hsum : (∑ j, T j).coeff e ≠ 0 := by
      rw [Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply, hOe] at he
      simpa using he
    have hterm : ∃ j, e ∈ Function.support (T j).coeff := by
      exact Set.mem_iUnion.mp (fastFiniteSumSupport T hsum)
    rcases hterm with ⟨j, hj⟩
    have hjlead : g.leadingNode c ≤ j := by
      by_contra hjnot
      have hjlt : j < g.leadingNode c := lt_of_not_ge hjnot
      have hzero : P.coefficient j = 0 := by
        simpa [P, r, MixedUnbalancedGeometry.clockRow] using
          g.leading_before c j hjlt
      have hfun : (fun _ : Space n => ((P.coefficient j : ℝ) : ℂ)) = fun _ => 0 := by
        funext t
        simp [hzero]
      have hconst : flagConstant (m := m) (n := n) (b := b)
          (fun _ => ((P.coefficient j : ℝ) : ℂ)) = (0 : FlagArray m n b) := by
        unfold flagConstant
        rw [hfun, fastOrdinaryGermAt_zero]
        exact map_zero (Hilbert16.Retest.CoefficientArray.constantHom m
          (ComplexOrdinaryGerm b))
      have hzeroTerm : T j = 0 := by simp [T, hconst]
      exact hj (by simp [hzeroTerm])
    have hlead : g.leadingNode 1 ≤ g.leadingNode c := by
      fin_cases c
      · exact le_of_lt (by simpa [otherMixedClock] using g.dominant_earlier)
      · exact le_rfl
    have hscale : Function.support (formalScale D j).coeff ⊆
        {e | fastEarlyZero (g.leadingNode 1) e} :=
      fastFormalScale_support_before (g.leadingNode 1) j (hlead.trans hjlead)
    have hT : Function.support (T j).coeff ⊆ {e | fastEarlyZero (g.leadingNode 1) e} :=
      fastSupportEarly_mul (g.leadingNode 1)
        (flagConstant m (fun _ => ((P.coefficient j : ℝ) : ℂ)))
        (formalScale D j)
        (fastFlagConstant_support_before (g.leadingNode 1)
          (fun _ => ((P.coefficient j : ℝ) : ℂ))) hscale
    exact hT hj

private theorem fastSupportEarly_pow (lead : Fin m) (x : FlagArray m n b)
    (hx : Function.support x.coeff ⊆ {e | fastEarlyZero lead e}) (r : ℕ) :
    Function.support (x ^ r).coeff ⊆ {e | fastEarlyZero lead e} := by
  induction r with
  | zero =>
      intro e he
      have he0 : e = 0 := by
        change (1 : Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm b)).coeff e ≠ 0 at he
        by_cases h : e = 0
        · exact h
        · simp [h] at he
      rw [he0]
      exact fastEarlyZero_zero lead
  | succ r ih =>
      rw [pow_succ]
      exact fastSupportEarly_mul lead (x ^ r) x ih hx

private theorem mixedMonomialShift_slope (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

private theorem mixedRecipeJet_slope_zero {e h q : ℕ}
    (layout : Space a ≃L[ℝ] MixedArguments e h q) :
    ∀ (word : List (Fin a)) (R : MixedTerminalRecipe a),
      (∀ sign p, (R.monomial sign p).slope = 0) →
      ∀ sign p, ((mixedRecipeJet layout word R).monomial sign p).slope = 0 := by
  intro word
  induction word with
  | nil =>
      intro R hR sign p
      simpa [mixedRecipeJet] using hR sign p
  | cons j rest ih =>
      intro R hR sign p
      have hrest : ∀ sign p, ((mixedRecipeJet layout rest R).monomial sign p).slope = 0 :=
        ih R hR
      change (mixedMonomialShift ((mixedRecipeJet layout rest R).monomial sign (p / 11))
        (p % 11)).slope = 0
      rw [mixedMonomialShift_slope]
      exact hrest sign (p / 11)

private theorem mixedFastRecipe_slope_zero :
    ∀ sign p, ((mixedFastRecipe C).monomial sign p).slope = 0 := by
  classical
  intro sign p
  change (if ht : ∃ t, mixedFastRecipeNumbering t = p then
      mixedFastRecipeMonomial ht.choose
    else mixedFastRecipeMonomial (0, 0, 0, 0)).slope = 0
  split_ifs <;> simp [mixedFastRecipeMonomial]

private theorem fastFormalDetuning_zero {A : PrimitiveFlagMap (.mixed S C) D} :
    formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
  simp [formalDetuning, flagConstant, fastOrdinaryGermAt_zero]

private theorem fastMixedMonomial_support_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (μ : MixedMonomial) (hμ : μ.slope = 0) :
    Function.support ((mixedMonomialArray A μ).coeff) ⊆
      {e | fastEarlyZero (g.leadingNode 1) e} := by
  have hclock0 := fastFormalClock_support_before g 0
  have hclock1 := fastFormalClock_support_before g 1
  have hinv0 := fastInverse_support_early (g.leadingNode 1)
    (formalClock D (A.clockExpression 0)) hclock0
  have hinv1 := fastInverse_support_early (g.leadingNode 1)
    (formalClock D (A.clockExpression 1)) hclock1
  have hdet : formalDetuning A μ.slope = formalClock D (A.clockExpression 1) := by
    rw [hμ]
    exact fastFormalDetuning_zero
  unfold mixedMonomialArray
  rw [hdet]
  have hfd := fastSupportEarly_mul (g.leadingNode 1)
    (formalDecayRate D (A.clockExpression 0) (μ.rate 0))
    (formalDecayRate D (A.clockExpression 1) (μ.rate 1))
    (fastFormalDecayRate_support_before g 0 (μ.rate 0))
    (fastFormalDecayRate_support_before g 1 (μ.rate 1))
  have hclockPowers := fastSupportEarly_mul (g.leadingNode 1)
    (formalClock D (A.clockExpression 0) ^ μ.clockPower 0)
    (formalClock D (A.clockExpression 1) ^ μ.clockPower 1)
    (fastSupportEarly_pow (g.leadingNode 1) _ hclock0 (μ.clockPower 0))
    (fastSupportEarly_pow (g.leadingNode 1) _ hclock1 (μ.clockPower 1))
  have hpre := fastSupportEarly_mul (g.leadingNode 1) _ _ hfd hclockPowers
  have hinversePowers := fastSupportEarly_mul (g.leadingNode 1)
    (Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0)
    (Ring.inverse (formalClock D (A.clockExpression 1)) ^ μ.inversePower 1)
    (fastSupportEarly_pow (g.leadingNode 1) _ hinv0 (μ.inversePower 0))
    (fastSupportEarly_pow (g.leadingNode 1) _ hinv1 (μ.inversePower 1))
  have hdetuningPowers := fastSupportEarly_mul (g.leadingNode 1)
    (formalClock D (A.clockExpression 1) ^ μ.detuningPower)
    (Ring.inverse (formalClock D (A.clockExpression 1)) ^ μ.inverseDetuningPower)
    (fastSupportEarly_pow (g.leadingNode 1) _ hclock1 μ.detuningPower)
    (fastSupportEarly_pow (g.leadingNode 1) _ hinv1 μ.inverseDetuningPower)
  have hbeforeInv := fastSupportEarly_mul (g.leadingNode 1)
    ((formalDecayRate D (A.clockExpression 0) (μ.rate 0) *
      formalDecayRate D (A.clockExpression 1) (μ.rate 1)) *
      (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
        formalClock D (A.clockExpression 1) ^ μ.clockPower 1))
    (Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0 *
      Ring.inverse (formalClock D (A.clockExpression 1)) ^ μ.inversePower 1)
    hpre hinversePowers
  exact fastSupportEarly_mul (g.leadingNode 1)
    (((formalDecayRate D (A.clockExpression 0) (μ.rate 0) *
      formalDecayRate D (A.clockExpression 1) (μ.rate 1)) *
      (formalClock D (A.clockExpression 0) ^ μ.clockPower 0 *
        formalClock D (A.clockExpression 1) ^ μ.clockPower 1)) *
      (Ring.inverse (formalClock D (A.clockExpression 0)) ^ μ.inversePower 0 *
        Ring.inverse (formalClock D (A.clockExpression 1)) ^ μ.inversePower 1))
    (formalClock D (A.clockExpression 1) ^ μ.detuningPower *
      Ring.inverse (formalClock D (A.clockExpression 1)) ^ μ.inverseDetuningPower)
    hbeforeInv hdetuningPowers

private theorem fastMixedTerm_support_before {A : PrimitiveFlagMap (.mixed S C) D}
    (word : List (Fin a)) (g : MixedUnbalancedGeometry A 1) (sign : Bool) (p : ℕ) :
    Function.support
      ((mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign p).coeff) ⊆
        {e | fastEarlyZero (g.leadingNode 1) e} := by
  have hμ : ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign p).slope = 0 :=
    mixedRecipeJet_slope_zero C.layout word (mixedFastRecipe C)
      mixedFastRecipe_slope_zero sign p
  apply fastSupportEarly_mul (g.leadingNode 1)
    (flagConstant m (mixedTermFunction (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign p))
    (mixedMonomialArray A ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign p))
  · exact fastFlagConstant_support_before (g.leadingNode 1) _
  · exact fastMixedMonomial_support_before g _ hμ

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_array_before {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a)) (g : MixedUnbalancedGeometry A 1) :
    ∀ (sign : Bool) (e : Space m),
      (mixedTerminalArray (fun (x : MixedRegime) => mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign).coeff
            (exponentOfCoordinates m e) ≠
          0 →
        ∀ l < g.leadingNode 1, e l = 0 := by
  intro sign e hcoeff l hl
  have hcoeff' : exponentOfCoordinates m e ∈
      Function.support
        (Hilbert16.OneRateLayers.flagSum
          (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign)).coeff := by
    change (Hilbert16.OneRateLayers.flagSum
      (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign)).coeff
        (exponentOfCoordinates m e) ≠ 0
    simpa only [mixedTerminalArray] using hcoeff
  have hterm := fastFlagSumSupport
    (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign) hcoeff'
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hterm
  have hearly := fastMixedTerm_support_before word g sign p hp
  have hcoordinate := hearly l hl
  simpa only [exponentCoordinates_ofCoordinates] using hcoordinate

end Hilbert16.MixedLayers
